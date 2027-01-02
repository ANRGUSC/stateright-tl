//! Parse one self-contained Rust transition into a topologically ordered DAG.
//! Callers must validate arithmetic ranges and compile the same source as Rust.
//! Names refer only to parameters and prior scalar bindings in this function.
use std::collections::HashMap;
use syn::{
    BinOp, Block, Expr, Ident, Lit, LitInt, Pat, Stmt, Token, Type, UnOp,
    parse::{Parse, ParseStream},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    Const(u64),
    State(usize),
    Input,
    Add(usize, usize),
    Mul(usize, usize),
    Div(usize, u64),
    Mod(usize, u64),
    Eq(usize, usize),
    Lt(usize, usize),
    Ite(usize, usize, usize),
}

#[derive(Clone, Debug)]
pub struct Program {
    pub nodes: Vec<Node>,
    pub outputs: Vec<usize>,
}

struct Step(usize, Block);

fn word(p: ParseStream, expected: &str) -> syn::Result<()> {
    let name = p.parse::<Ident>()?;
    if name != expected {
        return Err(syn::Error::new(name.span(), format!("expected {expected}")));
    }
    Ok(())
}

fn array(p: ParseStream) -> syn::Result<usize> {
    let a;
    syn::bracketed!(a in p);
    word(&a, "u64")?;
    a.parse::<Token![;]>()?;
    let n = a.parse::<LitInt>()?;
    if !matches!(n.suffix(), "" | "usize") || !a.is_empty() {
        return Err(a.error("expected literal array size"));
    }
    n.base10_parse()
}

impl Parse for Step {
    fn parse(p: ParseStream) -> syn::Result<Self> {
        p.parse::<Option<Token![pub]>>()?;
        p.parse::<Token![fn]>()?;
        word(p, "step")?;
        let args;
        syn::parenthesized!(args in p);
        word(&args, "s")?;
        args.parse::<Token![:]>()?;
        let size = array(&args)?;
        args.parse::<Token![,]>()?;
        word(&args, "input")?;
        args.parse::<Token![:]>()?;
        word(&args, "u64")?;
        args.parse::<Option<Token![,]>>()?;
        if !args.is_empty() {
            return Err(args.error("unexpected parameters"));
        }
        p.parse::<Token![->]>()?;
        if array(p)? != size || size == 0 {
            return Err(p.error("expected matching nonempty state arrays"));
        }
        Ok(Self(size, p.parse()?))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Bool,
    Word,
}

#[derive(Clone, Copy)]
struct Value(usize, Kind);

struct Builder {
    size: usize,
    typed: Vec<usize>,
    same_type: Vec<(usize, usize)>,
    names: HashMap<String, Value>,
    nodes: Vec<Node>,
}

fn ident(p: &Pat) -> Result<String, String> {
    match p {
        Pat::Ident(i)
            if i.attrs.is_empty()
                && i.by_ref.is_none()
                && i.mutability.is_none()
                && i.subpat.is_none() =>
        {
            Ok(i.ident.to_string())
        }
        _ => Err("expected immutable scalar binding".into()),
    }
}

fn scalar(e: &Expr) -> Result<&LitInt, String> {
    match e {
        Expr::Lit(l) if l.attrs.is_empty() => {
            if let Lit::Int(n) = &l.lit {
                Ok(n)
            } else {
                Err("expected integer".into())
            }
        }
        Expr::Paren(p) if p.attrs.is_empty() => scalar(&p.expr),
        _ => Err("expected literal integer".into()),
    }
}

impl Builder {
    fn node(&mut self, n: Node, k: Kind) -> Value {
        let index = self.nodes.len();
        match n {
            Node::Input | Node::State(_) => self.typed.push(index),
            Node::Add(a, _) | Node::Mul(a, _) | Node::Div(a, _) | Node::Mod(a, _) => {
                self.same_type.push((index, a))
            }
            Node::Ite(_, a, b) if k == Kind::Word => {
                self.same_type.extend([(index, a), (index, b)])
            }
            _ => {}
        }
        self.nodes.push(n);
        Value(index, k)
    }

    fn expect(&mut self, e: &Expr, k: Kind) -> Result<usize, String> {
        let v = self.expr(e)?;
        if v.1 != k {
            return Err("boolean/integer type mismatch".into());
        }
        Ok(v.0)
    }

    fn expr(&mut self, e: &Expr) -> Result<Value, String> {
        use Kind::*;
        use Node::*;
        match e {
            Expr::Paren(x) if x.attrs.is_empty() => self.expr(&x.expr),
            Expr::Lit(x) if x.attrs.is_empty() => match &x.lit {
                Lit::Int(n) if matches!(n.suffix(), "" | "u64") => {
                    if n.suffix() == "u64" {
                        self.typed.push(self.nodes.len());
                    }
                    Ok(self.node(Const(n.base10_parse().map_err(|e| e.to_string())?), Word))
                }
                Lit::Bool(b) => Ok(self.node(Const(b.value.into()), Bool)),
                _ => Err("unsupported literal".into()),
            },
            Expr::Index(x)
                if x.attrs.is_empty()
                    && matches!(&*x.expr,Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident("s")) =>
            {
                let n = scalar(&x.index)?;
                if !matches!(n.suffix(), "" | "usize") {
                    return Err("invalid state index type".into());
                }
                let i = n.base10_parse().map_err(|e| e.to_string())?;
                if i >= self.size {
                    return Err("invalid state index".into());
                }
                Ok(self.node(State(i), Word))
            }
            Expr::Path(x) if x.attrs.is_empty() && x.qself.is_none() => {
                let name = x.path.get_ident().ok_or("expected local name")?.to_string();
                self.names
                    .get(&name)
                    .copied()
                    .ok_or_else(|| format!("unknown name {name}"))
            }
            Expr::Unary(x) if x.attrs.is_empty() && matches!(x.op, UnOp::Not(_)) => {
                let a = self.expect(&x.expr, Bool)?;
                let zero = self.node(Const(0), Bool);
                Ok(self.node(Eq(a, zero.0), Bool))
            }
            Expr::Binary(x) if x.attrs.is_empty() => {
                let Value(a, k) = self.expr(&x.left)?;
                let b = self.expect(&x.right, k)?;
                if k == Word {
                    self.same_type.push((a, b));
                }
                let n = match (&x.op, k) {
                    (BinOp::Add(_), Word) => Add(a, b),
                    (BinOp::Mul(_), Word) => Mul(a, b),
                    (BinOp::Div(_) | BinOp::Rem(_), Word) => {
                        let Const(d) = self.nodes[b] else {
                            return Err("expected constant divisor".into());
                        };
                        if d == 0 {
                            return Err("zero divisor".into());
                        }
                        if matches!(x.op, BinOp::Div(_)) {
                            Div(a, d)
                        } else {
                            Mod(a, d)
                        }
                    }
                    (BinOp::Eq(_), _) => return Ok(self.node(Eq(a, b), Bool)),
                    (BinOp::Lt(_), Word) => return Ok(self.node(Lt(a, b), Bool)),
                    (BinOp::Gt(_), Word) => return Ok(self.node(Lt(b, a), Bool)),
                    (BinOp::And(_), Bool) => return Ok(self.node(Ite(a, b, a), Bool)),
                    (BinOp::Or(_), Bool) => return Ok(self.node(Ite(a, a, b), Bool)),
                    (BinOp::Ne(_), _) | (BinOp::Le(_) | BinOp::Ge(_), Word) => {
                        let test = match x.op {
                            BinOp::Le(_) => Lt(b, a),
                            BinOp::Ge(_) => Lt(a, b),
                            _ => Eq(a, b),
                        };
                        let bit = self.node(test, Bool);
                        let zero = self.node(Const(0), Bool);
                        return Ok(self.node(Eq(bit.0, zero.0), Bool));
                    }
                    _ => return Err("unsupported operator or operand types".into()),
                };
                Ok(self.node(n, Word))
            }
            Expr::If(x) if x.attrs.is_empty() => {
                let cond = self.expect(&x.cond, Bool)?;
                let Value(a, k) = self.block(&x.then_branch)?;
                let (_, other) = x.else_branch.as_ref().ok_or("missing else")?;
                let v = match &**other {
                    Expr::Block(b) if b.attrs.is_empty() && b.label.is_none() => {
                        self.block(&b.block)?
                    }
                    Expr::If(_) => self.expr(other)?,
                    _ => return Err("unsupported else".into()),
                };
                if v.1 != k {
                    return Err("inconsistent if branch types".into());
                }
                Ok(self.node(Ite(cond, a, v.0), k))
            }
            _ => Err("unsupported scalar expression".into()),
        }
    }
    fn block(&mut self, b: &Block) -> Result<Value, String> {
        let [Stmt::Expr(e, None)] = &b.stmts[..] else {
            return Err("expected scalar branch".into());
        };
        self.expr(e)
    }
    fn binding(&mut self, s: &Stmt) -> Result<(), String> {
        let Stmt::Local(l) = s else {
            return Err("only let declarations allowed before result".into());
        };
        let init = l.init.as_ref().ok_or("missing initializer")?;
        if !l.attrs.is_empty() || init.diverge.is_some() {
            return Err("unsupported local declaration".into());
        }
        let v = self.expr(&init.expr)?;
        let name = if let Pat::Type(t) = &l.pat {
            let Type::Path(p) = &*t.ty else {
                return Err("unsupported local type".into());
            };
            let expected = if v.1 == Kind::Word { "u64" } else { "bool" };
            if !t.attrs.is_empty() || p.qself.is_some() || !p.path.is_ident(expected) {
                return Err("wrong local type".into());
            }
            if v.1 == Kind::Word {
                self.typed.push(v.0);
            }
            ident(&t.pat)?
        } else {
            ident(&l.pat)?
        };
        if name == "s" || name.starts_with("r#") {
            return Err("reserved binding".into());
        }
        self.names.insert(name, v);
        Ok(())
    }
}

pub fn extract(src: &str) -> Result<Program, String> {
    let Step(size, b) = syn::parse_str(src).map_err(|e| e.to_string())?;
    let Some((Stmt::Expr(Expr::Array(out), None), stmts)) = b.stmts.split_last() else {
        return Err("expected final array".into());
    };
    if !out.attrs.is_empty() || out.elems.len() != size {
        return Err("wrong output shape".into());
    }
    let mut builder = Builder {
        size,
        typed: vec![0],
        same_type: vec![],
        names: HashMap::from([("input".into(), Value(0, Kind::Word))]),
        nodes: vec![Node::Input],
    };
    for s in stmts {
        builder.binding(s)?
    }
    let outputs: Vec<usize> = out
        .elems
        .iter()
        .map(|e| builder.expect(e, Kind::Word))
        .collect::<Result<_, _>>()?;
    // Rust defaults unconstrained integers to i32. Propagate explicit u64
    // constraints in both directions, including from the returned array.
    let mut adj = vec![Vec::new(); builder.nodes.len()];
    for (a, b) in builder.same_type {
        adj[a].push(b);
        adj[b].push(a);
    }
    builder.typed.extend_from_slice(&outputs);
    let mut known = vec![false; adj.len()];
    while let Some(i) = builder.typed.pop() {
        if !known[i] {
            known[i] = true;
            builder.typed.extend_from_slice(&adj[i]);
        }
    }
    for (i, node) in builder.nodes.iter().enumerate() {
        if !known[i]
            && (matches!(node, Node::Add(..) | Node::Mul(..))
                || matches!(node,Node::Const(n) if *n>i32::MAX as u64))
        {
            return Err("ambiguous arithmetic, annotate as u64".into());
        }
    }
    Ok(Program {
        nodes: builder.nodes,
        outputs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn parse(body: &str) -> Result<Program, String> {
        extract(&format!(
            "pub fn step(s:[u64;1],input:u64)->[u64;1]{{{body}}}"
        ))
    }

    #[test]
    fn linear_sharing_and_shadowing() {
        let mut body = "let x: u64 = input;".to_string();
        for _ in 0..32 {
            body.push_str("let x = x + x;");
        }
        body.push_str("[x]");
        let p = parse(&body).unwrap();
        assert_eq!(p.outputs, [32]);
        assert_eq!(p.nodes.len(), 33);
        for i in 1..=32 {
            assert_eq!(p.nodes[i], Node::Add(i - 1, i - 1))
        }
    }

    #[test]
    fn integer_defaulting() {
        assert!(
            parse("let x = if input==2 { 50000 } else { 0 }; [if x*x>0 {1} else {0}]").is_err()
        );
        assert!(
            parse("let x:u64 = if input==2 { 50000 } else { 0 }; [if x*x>0 {1} else {0}]").is_ok()
        );
    }

    #[test]
    fn typed_lowering() {
        let src = "fn step(s:[u64;2],input:u64,)->[u64;2]{
            let d = 0x4u64;
            let p: bool = !(s[0] != input) || input >= d && s[1] <= d;
            let v = if p { (input * 2) % d } else if s[0] > s[1] { s[0] / d } else { 0 };
            [v, v]
        }";
        let p = extract(src).unwrap();
        assert_eq!(p.outputs, [p.nodes.len() - 1; 2]);
        assert!(p.nodes.iter().any(|n| matches!(n, Node::Div(_, 4))));
        assert!(p.nodes.iter().any(|n| matches!(n, Node::Mod(_, 4))));
    }

    #[test]
    fn rejects_unsupported_or_ill_typed_code() {
        for body in [
            "let mut x=input; [x]",
            "let x=unsafe {input}; [x]",
            "[input as u64]",
            "let x: bool = 0; [0]",
            "let s=input; [s[0]]",
            "[s[input]]",
            "[s[1]]",
            "[if input {0} else {1}]",
            "[if true {0} else {false}]",
            "[false]",
            "[input/0]",
            "[input%input]",
            "[0u32]",
            "[!input]",
            "[input + true]",
            "[foo(input)]",
            "[input, input]",
            "[0; 1]",
            "[input];",
            "return [input];",
            "#[cfg(any())] let x=input; [x]",
            "[if true {0} else {panic!()}]",
        ] {
            assert!(parse(body).is_err(), "{body}");
        }
        for src in [
            "fn step(s:[u64;1], input:u64)->[u64;2]{[0,1]}",
            "fn step(s:[u64;1], input:u32)->[u64;1]{[0]}",
            "fn step(s:[u64;1], input:u64)->[u64;1]{[0]} fn extra() {}",
        ] {
            assert!(extract(src).is_err(), "{src}");
        }
    }
}
