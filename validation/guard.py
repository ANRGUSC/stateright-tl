"""Linux launcher for a trusted, single-process checker emitting one JSON result."""

import json, os, resource, signal, subprocess, sys, tempfile


def run(argv, mib, seconds):
    if not sys.platform.startswith("linux") or mib <= 0 or seconds <= 0:
        raise ValueError("requires Linux and positive limits")

    def limits():
        budget = mib * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (budget, budget))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    with tempfile.TemporaryFile() as out:
        child = subprocess.Popen(
            argv, stdout=out, start_new_session=True, preexec_fn=limits
        )
        try:
            status = child.wait(timeout=seconds)
        except (subprocess.TimeoutExpired, KeyboardInterrupt) as ex:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
            return {
                "Inconclusive": (
                    "Cancelled" if isinstance(ex, KeyboardInterrupt) else "Timeout"
                )
            }
        if status:
            return {"Inconclusive": {"child_status": status}}
        out.seek(0)
        raw = out.read(8 * 1024 * 1024 + 1)
        if len(raw) > 8 * 1024 * 1024:
            raise ValueError("result too large")
        data = json.loads(raw)
        verdict = data.get("verdict", data) if isinstance(data, dict) else data
        if verdict in ("Verified", "Unreachable") or (
            isinstance(verdict, dict)
            and len(verdict) == 1
            and next(iter(verdict)) in ("Inconclusive", "Violated", "Witness")
        ):
            return data
        raise ValueError("unrecognized verdict")


if __name__ == "__main__":
    try:
        response = run(sys.argv[3:], int(sys.argv[1]), float(sys.argv[2]))
    except (
        IndexError,
        OSError,
        ValueError,
        subprocess.SubprocessError,
        RecursionError,
    ) as e:
        response = {"Inconclusive": str(e)}
    print(json.dumps(response))
    if isinstance(response, dict) and "Inconclusive" in response.get(
        "verdict", response
    ):
        sys.exit(2)
