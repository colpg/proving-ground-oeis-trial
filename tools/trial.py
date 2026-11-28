#!/usr/bin/env python3
"""trial.py [--limit N] [--budget SECONDS]

Builds each module named in statements.txt with `lake build`, one at a time, and writes what
happened to report.json and to the terminal: built or not, how long it took, and the first error.

It answers one question: under the Lean release that the judge can run, do these statement files
still build? It judges nothing and proves nothing.

Run it only on a throwaway machine: building a dependency runs that dependency's code. It reads
statements.txt and writes report.json. Needs Python 3.11 and `lake` on the path. It always exits
with 0 when it could run at all; the report is the result."""
import argparse, json, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def build(target, limit):
    t0 = time.time()
    try:
        r = subprocess.run(["lake", "build", target], cwd=ROOT, capture_output=True, text=True, timeout=limit)
        out, code = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        out, code = (e.stdout or b"").decode("utf-8", "replace") + "\ntimed out", 124
    errors = [l for l in out.split("\n") if l.startswith("error:") or ": error:" in l]
    return {"target": target, "built": code == 0, "exit": code, "seconds": round(time.time() - t0, 1),
            "first_error": (errors[0][:300] if errors else ""), "errors": len(errors),
            "error_lines": [e[:300] for e in errors[:120]]}


def quoted(module):
    """A module name as Lake reads it: a part that is a number is written between « and »."""
    return ".".join("«%s»" % part if part.isdigit() else part for part in module.split("."))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False)
    ap.add_argument("--limit", type=int, default=0, help="build only the first N statements")
    ap.add_argument("--budget", type=int, default=6000, help="stop starting new builds after this many seconds")
    a = ap.parse_args()
    modules = [l.strip() for l in open(os.path.join(ROOT, "statements.txt"), encoding="utf-8") if l.strip()]
    if a.limit: modules = modules[:a.limit]
    start = time.time()
    # What every statement file imports, first and by itself, so its cost is not charged to a statement.
    base = build("+FormalConjecturesUtil", 5400)
    print("%-8s %-44s %6.0fs  %s" % ("built" if base["built"] else "FAILED", "FormalConjecturesUtil (their shared library)", base["seconds"], base["first_error"][:150]), flush=True)
    for line in base["error_lines"]: print("    " + line, flush=True)
    rows, skipped = [], 0
    if not base["built"]:
        # Every statement file imports that library, so none of them can build either. Trying
        # them would only rebuild the same failure once for each.
        skipped, modules_to_try = len(modules), []
        print("\nthe shared library did not build, so no statement file was tried")
    else:
        modules_to_try = modules
    for m in modules_to_try:
        if time.time() - start > a.budget:
            skipped += 1; continue
        row = build("+" + quoted(m), 900); rows.append(row)
        print("%-8s %-44s %6.0fs  %s" % ("built" if row["built"] else "FAILED", m, row["seconds"], row["first_error"][:150]), flush=True)
    built = sum(r["built"] for r in rows)
    summary = {"base": base, "statements": len(modules), "tried": len(rows), "built": built, "failed": len(rows) - built,
               "not_tried": skipped, "seconds": round(time.time() - start)}
    json.dump({"summary": summary, "rows": rows}, open(os.path.join(ROOT, "report.json"), "w", encoding="utf-8"), indent=1)
    print("\n%d of %d tried statement files built; %d failed; %d not tried; %d s in all" % (built, len(rows), len(rows) - built, skipped, summary["seconds"]))


if __name__ == "__main__":
    main()
