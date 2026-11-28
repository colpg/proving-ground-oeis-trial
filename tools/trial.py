#!/usr/bin/env python3
"""trial.py [--list FILE] [--limit N] [--budget SECONDS]

Two questions about the statement files named in statements.txt, answered on a throwaway machine
under the Lean release that the judge can run. It judges nothing and proves nothing.

1. Does the shared library that every statement file imports still build? If it does, each file
   is built as it stands.
2. If it does not: how many of the files stand on Mathlib alone? Each file is copied, at run time
   and on the machine only, into Ported/ with four mechanical changes, and the copy is built:
     - the import of the shared library becomes an import of Mathlib;
     - an import of another OEIS file becomes an import of that file's copy;
     - the attribute entries that the shared library defines (`category`, `AMS`, `formal_proof`, `question`)
       are removed, and any other attribute in the same list is kept;
     - a line that switches off one of the shared library's own linters is removed.
   No statement's text is touched, and nothing of theirs is committed to this repository. A file
   that uses anything else from the shared library is counted, by name of what it uses, and is
   not built.

Run it only on a throwaway machine: building a dependency runs that dependency's code. It reads
statements.txt and the fetched dependency, writes Ported/*.lean and report.json. Needs Python 3.11
and `lake` on the path. It exits with 0 whenever it could run at all; the report is the result."""
import argparse, json, os, re, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEIRS = os.path.join(ROOT, ".lake", "packages", "formal_conjectures")
UTIL_IMPORT = re.compile(r"^(public |public meta |meta )?import FormalConjecturesUtil\s*$", re.M)
OEIS_IMPORT = re.compile(r"^(public |public meta |meta )?import FormalConjectures\.OEIS\.«?(\d+)»?\s*$", re.M)
OTHER_IMPORT = re.compile(r"^(?:public |public meta |meta )?import (?!Mathlib)(\S+)", re.M)
ATTRIBUTES = re.compile(r"@\[([^\]]*)\](\s*)")
# A linter option that the shared library defines, switched off before a statement on a line of its own.
THEIR_OPTION = re.compile(r"^set_option linter\.style\.formal_proof_palomar \w+ in[ \t]*\n", re.M)
# The entries of an attribute list that the shared library defines.
THEIR_ATTRIBUTES = ("category", "AMS", "formal_proof", "question")
# Things the shared library defines beyond the attribute. A file that uses one is not ported.
NEEDS_THEIRS = ("answer(", "FormalConjecturesForMathlib", "FormalConjecturesUtil")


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


def entries(inside):
    """The entries of an attribute list, split at commas that are not inside a string."""
    out, cur, quote = [], "", False
    for ch in inside:
        if ch == '"': quote = not quote
        if ch == "," and not quote:
            out.append(cur); cur = ""
        else:
            cur += ch
    return [e.strip() for e in out + [cur] if e.strip()]


def without_their_attributes(text):
    """Drop the entries the shared library defines from every attribute list, and a list left empty."""
    def one(m):
        kept = [e for e in entries(m.group(1)) if e.split()[0] not in THEIR_ATTRIBUTES]
        if len(kept) == len(entries(m.group(1))): return m.group(0)
        return "@[%s]%s" % (", ".join(kept), m.group(2)) if kept else ""
    return ATTRIBUTES.sub(one, text)


def port(number, done):
    """Copy one OEIS file into Ported/, with the three changes. Returns why not, or None."""
    if number in done: return done[number]
    done[number] = None
    src = os.path.join(THEIRS, "FormalConjectures", "OEIS", number + ".lean")
    if not os.path.exists(src):
        done[number] = "no such file in their repository"; return done[number]
    text = open(src, encoding="utf-8").read()
    body = without_their_attributes(UTIL_IMPORT.sub(lambda m: (m.group(1) or "") + "import Mathlib", text))
    body = THEIR_OPTION.sub("", body)
    for word in NEEDS_THEIRS:
        if word in OEIS_IMPORT.sub("", body):
            done[number] = "uses " + word.rstrip("("); return done[number]
    other = [m for m in OTHER_IMPORT.findall(body) if not m.startswith("FormalConjectures.OEIS.")]
    if other:
        done[number] = "imports " + other[0]; return done[number]
    for _, dep in OEIS_IMPORT.findall(body):
        why = port(dep, done)
        if why:
            done[number] = "imports OEIS %s, which %s" % (dep, why); return done[number]
    body = OEIS_IMPORT.sub(lambda m: (m.group(1) or "") + "import Ported.N" + m.group(2), body)
    os.makedirs(os.path.join(ROOT, "Ported"), exist_ok=True)
    open(os.path.join(ROOT, "Ported", "N%s.lean" % number), "w", encoding="utf-8").write(body)
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], allow_abbrev=False)
    ap.add_argument("--list", default="statements.txt", help="the file that names the statement files")
    ap.add_argument("--limit", type=int, default=0, help="take only the first N statement files")
    ap.add_argument("--budget", type=int, default=9000, help="stop starting new builds after this many seconds")
    a = ap.parse_args()
    if os.path.basename(a.list) != a.list or not a.list.endswith(".txt"): sys.exit("--list names a .txt file in this repository's top directory")
    modules = [l.strip() for l in open(os.path.join(ROOT, a.list), encoding="utf-8") if l.strip()]
    if a.limit: modules = modules[:a.limit]
    start = time.time()
    show = lambda row, name: print("%-8s %-46s %6.0fs  %s" % ("built" if row["built"] else "FAILED", name, row["seconds"], row["first_error"][:150]), flush=True)

    base = build("+FormalConjecturesUtil", 5400)
    show(base, "FormalConjecturesUtil (their shared library)")
    for line in base["error_lines"]: print("    " + line, flush=True)

    rows, not_ported, skipped, mode = [], {}, 0, "as they stand"
    if base["built"]:
        targets = [(m, "+" + quoted(m)) for m in modules]
    else:
        mode = "copies that stand on Mathlib alone"
        print("\nthe shared library did not build; trying %s\n" % mode, flush=True)
        done, targets = {}, []
        for m in modules:
            number = m.rsplit(".", 1)[1]
            why = port(number, done)
            if why: not_ported[m] = why
            else: targets.append((m, "+Ported.N" + number))
        for m, why in not_ported.items(): print("%-8s %-46s          %s" % ("skipped", m, why), flush=True)
    for name, target in targets:
        if time.time() - start > a.budget:
            skipped += 1; continue
        row = build(target, 900); row["statement_file"] = name; rows.append(row); show(row, name)
    built = sum(r["built"] for r in rows)
    reasons = {}
    for why in not_ported.values():
        key = re.sub(r"OEIS \d+", "another OEIS file", why); reasons[key] = reasons.get(key, 0) + 1
    summary = {"list": a.list, "mode": mode, "base_built": base["built"], "base_errors": base["errors"], "statement_files": len(modules),
               "not_ported": len(not_ported), "not_ported_reasons": reasons, "tried": len(rows), "built": built,
               "failed": len(rows) - built, "not_tried_for_time": skipped, "seconds": round(time.time() - start)}
    json.dump({"summary": summary, "base": base, "not_ported": not_ported, "rows": rows},
              open(os.path.join(ROOT, "report.json"), "w", encoding="utf-8"), indent=1)
    print("\n" + json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
