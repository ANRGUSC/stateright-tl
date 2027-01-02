"""Run after validate_portfolio.py. Check each reachable row with actual Spock."""
from validate_portfolio import binary,os,sp,tempfile,json,Path
import re
for m in ["raft","reno"]:
    for v in ["ok","mutant"]:
        spec,states,rows=json.loads(sp.check_output([binary,"fixture",m,"16","6",v]))
        with tempfile.TemporaryDirectory() as d:
            file=Path(d)/"row.spock"
            for i,s in enumerate(states):
                init=", ".join(f"v{j}: {x}" for j,x in enumerate(s))
                if not i: assert "State { "+init+" }" in spec
                src=spec.replace("struct State { ","struct State { tag: Int, ")
                src=re.sub(r'init\(\) -> State \{ State \{ [^}]+', 'init() -> State { State { tag: 16, '+init+' ',src)
                src=src.replace('any x in 0..16 { State {','require self.tag == 16; any x in 0..16 { State { tag: x,')
                tests=[]
                for k,a,t,bad in rows:
                    if k!=i:continue
                    vals=[f'self.v{j} == {x}' for j,x in enumerate(t)]
                    vals.append("!self.safe()" if bad else "self.safe()")
                    tests.append(f'(self.tag != {a} || ('+' && '.join(vals)+'))')
                assert len(tests)==16
                src=src.replace('impl State {','impl State { fn matches_row(self) -> Bool { '+' && '.join(tests)+' }').replace('invariants = [State::safe]', 'invariants = [State::matches_row]')
                def check(code):
                    file.write_text(code)
                    r=sp.run([os.environ["SPOCK"],"check","--no-cache","--json",file],capture_output=True,text=True,timeout=5)
                    return json.loads(r.stdout)
                r=check(src)
                assert r["outcome"]["kind"]=="ok" and r["distinct"]==17 and r["unchecked"]==[],r
                if not i:
                    assert check(src.replace("self.v0 == ","self.v0 != ",1))["outcome"]["kind"]=="invariant"
            print(m,v,len(states),len(rows))
