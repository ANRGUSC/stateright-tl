// Small functions aimed at the places where a lowering goes wrong quietly.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum E {
    A = 7,
    #[default]
    B = 3,
    C = 5,
}

const LIMIT: u8 = 200;
const WIDE: u32 = LIMIT as u32 * 2;

#[derive(Clone, Copy)]
struct P {
    lo: u8,
    hi: u16,
}

impl P {
    const ONE: Self = Self { lo: 1, hi: 1 };
    const fn make(lo: u8) -> Self {
        Self { lo, ..Self::ONE }
    }
    fn bump(&mut self) -> u8 {
        self.lo += 1;
        self.lo
    }
    fn by_value(mut self) -> u8 {
        self.lo = self.lo.wrapping_add(9);
        self.lo
    }
    fn by_value_with(self, x: u8) -> u8 {
        self.lo.wrapping_mul(2).wrapping_add(x)
    }
}

struct S {
    a: u8,
    b: u16,
    i: i8,
    e: E,
    f: bool,
    p: P,
}

impl S {
    // return inside nested branches must stop every later effect, but only on its path
    fn nested_return(&mut self, x: u8) -> u8 {
        if x < 100 {
            if x < 50 {
                self.a = 1;
                if self.f {
                    return 10;
                }
                self.a = 2;
            } else {
                return 20;
            }
            self.b = 3;
        }
        self.a = self.a.wrapping_add(1);
        self.a
    }
    fn return_in_match(&mut self, x: u8) -> u8 {
        let y = match self.e {
            E::A => return 1,
            E::B if x > 3 => {
                self.b = 9;
                x
            }
            E::B | E::C => {
                if self.f {
                    return 2;
                }
                x / 2
            }
        };
        self.a = y;
        y
    }
    // the callee returning must not end the caller
    fn callee_return(&mut self, x: u8) -> u8 {
        let y = self.nested_return(x);
        self.b = 77;
        y
    }
    fn early_unit(&mut self, x: u8) {
        if x == 0 {
            return;
        }
        if x == 1 {
            self.a = 1;
            return;
        } else if x == 2 {
            self.a = 2;
        } else {
            self.a = 3;
        }
        self.f = !self.f;
    }
    // the guard of the right operand applies only when it is evaluated
    fn and_guard(&self, x: u8) -> bool {
        self.a != 0 && x / self.a > 1
    }
    fn or_guard(&self, x: u8) -> bool {
        self.a == 0 || x % self.a == 1 || x - self.a > 3
    }
    fn effect_in_condition(&mut self, x: u8) -> u8 {
        if self.f && self.p.bump() > x {
            return self.p.lo;
        }
        self.a
    }
    // the right side of a compound assignment is evaluated first, a left operand is read first
    fn compound_order(&mut self) -> u16 {
        self.p.lo += self.p.bump();
        self.b = self.p.lo as u16 + self.p.bump() as u16;
        self.b
    }
    // a by-value receiver is copied before the arguments run
    fn receiver_order(&mut self) -> u8 {
        self.p.by_value_with(self.p.bump())
    }
    // widths: 8-bit arithmetic must overflow at 256 although the result is wider
    fn narrow_then_widen(&self, x: u8) -> u32 {
        (self.a + x) as u32
    }
    fn widen_then_add(&self, x: u8) -> u32 {
        self.a as u32 + x as u32
    }
    fn truncate(&self) -> u8 {
        (self.b as u32 * 3) as u8
    }
    fn sign_extend(&self) -> u16 {
        self.i as u16
    }
    fn sign_to_wide(&self) -> i32 {
        self.i as i32 - self.b as i32
    }
    fn bool_cast(&self) -> u8 {
        self.f as u8 + 254 + self.a
    }
    fn signed_compare(&self, y: i8) -> bool {
        self.i < y || -self.i > y
    }
    fn signed_ops(&self, y: i8) -> i8 {
        self.i / y + self.i % y - (self.i >> 1)
    }
    fn signed_mul(&self, y: i8) -> i8 {
        self.i * y
    }
    fn unsigned_abs(&self, y: i8) -> u8 {
        (self.i - y).unsigned_abs()
    }
    fn shifts(&self, n: u8) -> u8 {
        (self.a << n) | (self.a >> (n / 2))
    }
    fn wide_shift(&self, n: u32) -> u16 {
        self.b >> n
    }
    fn signed_shift(&self, n: i8) -> u16 {
        self.b << n
    }
    fn compound(&mut self, x: u8) {
        self.a -= x;
        self.a *= 3;
        self.b <<= x;
        self.a /= x;
        self.b |= 1;
        self.b ^= x as u16;
        self.f &= x > 2;
    }
    fn saturating(&self, x: u8) -> u8 {
        self.a
            .saturating_add(x)
            .min(self.a.saturating_mul(x))
            .max(x.saturating_sub(self.a))
    }
    fn wrapping(&self, x: u8) -> u8 {
        self.a.wrapping_add(x).wrapping_mul(x).wrapping_sub(self.a)
    }
    fn wrapping_signed(&self, y: i8) -> i8 {
        self.i.wrapping_sub(y).wrapping_mul(3)
    }
    fn unwrap(&self, x: u8) -> u8 {
        self.a.checked_sub(x).unwrap() + x.checked_div(self.a).expect("zero")
    }
    fn unwrap_or(&self, x: u8) -> u8 {
        u8::try_from(self.b)
            .unwrap_or(LIMIT)
            .checked_mul(x)
            .unwrap_or(u8::MAX)
    }
    fn let_else(&mut self, x: u8) -> u8 {
        let Some(y) = self.a.checked_sub(x) else {
            self.f = false;
            return 99;
        };
        self.a = y;
        y
    }
    fn if_let(&self, x: u8) -> u8 {
        if let Some(y) = self.a.checked_add(x) {
            y
        } else {
            0
        }
    }
    fn clamp(&self, x: u8, y: u8) -> u8 {
        self.a.clamp(x, y).div_ceil(3).abs_diff(x)
    }
    fn div_ceil_zero(&self, x: u8) -> u8 {
        self.a.div_ceil(x)
    }
    fn match_ints(&self, x: u8) -> u16 {
        match x {
            0 => 1,
            1 | 2 => self.b,
            3..=9 => x as u16,
            LIMIT => WIDE as u16,
            n if n > self.a => 5,
            other => other as u16 * 256,
        }
    }
    fn match_signed(&self) -> u8 {
        match self.i {
            -128 => 1,
            -5..=5 => 2,
            i8::MAX => 3,
            _ => 4,
        }
    }
    fn panic_arm(&mut self) -> u8 {
        match self.e {
            E::A => 1,
            E::C => panic!("no {:?}", self.a),
            _ => {
                self.e = E::default();
                self.e = if self.f { E::C } else { self.e };
                2
            }
        }
    }
    fn shadow(&mut self, x: u8) -> u8 {
        let y = x / 2;
        {
            let y = y.wrapping_add(self.a);
            self.a = y;
        }
        let mut z = y;
        if self.f {
            z = 7;
            let z: u8 = 9;
            self.p.lo = z;
        }
        let w;
        if x > 3 {
            w = z;
        } else {
            w = 0;
        }
        z.max(w)
    }
    fn nested_struct(&mut self, x: u8) -> u8 {
        let q = P::make(x);
        self.p = q;
        let old = self.p.by_value();
        self.p.hi = LIMIT as u16;
        old
    }
    fn replace(&mut self, x: u8) {
        if x > 4 {
            *self = Self {
                a: x,
                p: P { hi: 2, lo: 3 },
                ..*self
            };
        }
    }
    fn not_and_bits(&self, x: u8) -> u8 {
        !self.a & x ^ 0x0F
    }
    fn block_value(&self, x: u8) -> u8 {
        let y = {
            let t = x.min(9);
            t + 1
        };
        y * if self.f { 2 } else { 1 }
    }
}
