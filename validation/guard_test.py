import sys, unittest
from guard import run


class Limits(unittest.TestCase):
    def test_bad_result(self):
        for text in (
            '{"verdict":"Verified","complete_graph":null}',
            '{"verdict":"Verified","Inconclusive":"Timeout"}',
            '{"verdict":"Unreachable","verdict":"Verified"}',
            '{"verdict":"Verified","states":NaN}',
        ):
            with self.assertRaises(ValueError):
                run([sys.executable, "-c", f"print({text!r})"], 64, 3)

    def test_fail_closed(self):
        ok = """print('"Verified"',flush=True)"""
        for suffix in (
            "raise SystemExit(2)",
            "import time; time.sleep(10)",
            "import os,signal; os.kill(os.getpid(),signal.SIGKILL)",
            "x=bytearray(256*1024*1024)",
            "print('more')",
        ):
            try:
                result = run([sys.executable, "-c", ok + "\n" + suffix], 64, 0.4)
            except ValueError:
                continue
            self.assertIn("Inconclusive", result)
        self.assertEqual(run([sys.executable, "-c", ok], 64, 3), "Verified")


if __name__ == "__main__":
    unittest.main()
