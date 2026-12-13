"""Run a command and report its peak working set and wall time (Windows and POSIX)."""
import os
import subprocess
import sys
import time

command = sys.argv[1:]
if os.path.exists(command[0]):
    command[0] = os.path.abspath(command[0])
start = time.perf_counter()
p = subprocess.Popen(command)
p.wait()
wall = time.perf_counter() - start
if sys.platform == "win32":
    import ctypes
    from ctypes import wintypes

    class Counters(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
            (n, ctypes.c_size_t)
            for n in ["PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage",
                      "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
                      "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage"]
        ]

    c = Counters()
    c.cb = ctypes.sizeof(c)
    get = ctypes.WinDLL("psapi").GetProcessMemoryInfo
    get.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
    get(int(p._handle), ctypes.byref(c), c.cb)
    peak = c.PeakWorkingSetSize
else:
    import resource

    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024
print(f"peak_rss_mib={peak / 2**20:.1f} wall_s={wall:.2f} exit={p.returncode}", flush=True)
sys.exit(p.returncode)
