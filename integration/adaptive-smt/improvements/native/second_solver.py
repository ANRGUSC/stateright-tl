"""Parse and solve one SMT-LIB file: second_solver.py z3|bitwuzla FILE."""
import sys
import time

name, path = sys.argv[1:]
if name == "z3":
    import z3
    start = time.perf_counter()
    s = z3.SolverFor("QF_BV")
    s.from_file(path)
    parsed = time.perf_counter()
    result = str(s.check())
else:
    import bitwuzla
    start = time.perf_counter()
    p = bitwuzla.Parser(bitwuzla.TermManager(), bitwuzla.Options())
    p.parse(path, parse_only=True)
    parsed = time.perf_counter()
    result = str(p.bitwuzla().check_sat()).split(".")[-1].lower()
end = time.perf_counter()
print(f"{result} parse={(parsed-start)*1000:.3f} solve={(end-parsed)*1000:.3f}")
