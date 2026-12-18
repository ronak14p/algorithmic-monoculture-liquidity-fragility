"""Check every named project theorem and lemma against the Lean kernel's dependency report."""
from pathlib import Path
import re
import subprocess

files = [Path("AsiLiquidityFragility.lean"), *sorted(Path("AsiLiquidityFragility").rglob("*.lean"))]
names = []
for path in files:
    src = path.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial|opaque|set_option|instance|macro|notation|extern|elab|attribute|local|decreasing_by|termination_by|private|protected)\b|@\[", src)
    decls = re.findall(r"^(?:theorem|lemma)\s+(\w+)", src, re.M)
    assert len(decls) == len(re.findall(r"\b(?:theorem|lemma)\b", src))
    names.extend("Fragility." + n for n in decls)
assert names and len(names) == len(set(names))
check = Path(".lake/Audit.lean")
check.write_text("import AsiLiquidityFragility\n" + "".join("#print axioms " + n + "\n" for n in names))
result = subprocess.run(["lake","env","lean",str(check)],capture_output=True,text=True,check=True)
assert not result.stderr, result.stderr
out = result.stdout
assert len(out.splitlines()) == len(names), out
for n, line in zip(names,out.splitlines()):
    if line == f"'{n}' does not depend on any axioms":
        continue
    match = re.fullmatch("'" + re.escape(n) + r"' depends on axioms: \[(.*)\]", line)
    assert match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}, line
print(out,end="")
print(f"PASS {len(names)} named theorems and lemmas, standard dependencies only, zero forbidden tokens")
