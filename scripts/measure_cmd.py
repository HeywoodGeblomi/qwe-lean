#!/usr/bin/env python3
"""Run a command and record wall time, exit code, and peak RSS of the process tree.

Usage: measure_cmd.py <logfile> <metrics.tsv> <label> -- <cmd> [args...]

Peak RSS is the maximum of VmHWM over the command and its descendants, in KiB.
"""

from __future__ import annotations

import os
import subprocess
import sys
import time


def descendants(root: int) -> set[int]:
    children: dict[int, list[int]] = {}
    try:
        pids = [int(p) for p in os.listdir("/proc") if p.isdigit()]
    except OSError:
        return {root}
    for pid in pids:
        try:
            with open(f"/proc/{pid}/stat", encoding="utf-8") as f:
                stat = f.read()
            rparen = stat.rfind(")")
            ppid = int(stat[rparen + 2 :].split()[1])
        except (OSError, IndexError, ValueError):
            continue
        children.setdefault(ppid, []).append(pid)
    seen: set[int] = set()
    stack = [root]
    while stack:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        stack.extend(children.get(pid, []))
    return seen


def tree_hwm_kb(root: int) -> int:
    peak = 0
    for pid in descendants(root):
        try:
            with open(f"/proc/{pid}/status", encoding="utf-8") as f:
                for line in f:
                    if line.startswith("VmHWM:"):
                        peak = max(peak, int(line.split()[1]))
                        break
        except (OSError, ValueError, IndexError):
            continue
    return peak


def main(argv: list[str]) -> int:
    if len(argv) < 5 or "--" not in argv:
        print(
            "usage: measure_cmd.py <logfile> <metrics.tsv> <label> -- <cmd>...",
            file=sys.stderr,
        )
        return 2
    logfile, metrics, label = argv[1], argv[2], argv[3]
    cmd = argv[argv.index("--") + 1 :]
    start = time.time()
    peak = 0
    with open(logfile, "w", encoding="utf-8") as log:
        proc = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
        while True:
            peak = max(peak, tree_hwm_kb(proc.pid))
            rc = proc.poll()
            if rc is not None:
                break
            time.sleep(0.2)
        proc.wait()
        rc = proc.returncode if proc.returncode is not None else 1
    elapsed = time.time() - start
    with open(metrics, "a", encoding="utf-8") as f:
        f.write(f"{label}\t{rc}\t{elapsed:.1f}\t{peak}\n")
    print(f"{label}: exit={rc} elapsed={elapsed:.1f}s peak_rss_kb={peak}")
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
