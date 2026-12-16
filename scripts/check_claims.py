#!/usr/bin/env python3
"""Checks of PROTOCOL.md. Usage (from the repository root, after `lake build`): python3 scripts/check_claims.py

1. imports: trusted modules (TheoryLayer.Books.*, TheoryLayer.Drafts*, TheoryLayer.Examples.*, TheoryLayer.Library)
   import only Mathlib and trusted modules, and books import no examples; only TheoryLayer.Main and proof modules import proof modules
   (TheoryLayer.Proofs*); TheoryLayer.Main imports only TheoryLayer.Library and proof modules;
2. no sorry / admit / axiom / opaque in src/; trusted modules contain no theorem, lemma, example or tactic proof
   (`by`): proofs belong in proof files; files listed in FROZEN.sha256 (if any) are unchanged; every `def`, `abbrev`
   and `instance` of a trusted module is marked `noncomputable` (no code is generated for it);
3. `#print axioms` (scripts/Axioms.lean) for TheoryLayer.claims and TheoryLayer.examples reports exactly propext,
   Classical.choice and Quot.sound.
Exit 0 when everything passes."""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
IMPORT = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(\S+)")


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def header_imports(path):
    out = []
    for line in strip_comments(open(path, encoding="utf-8").read()).split("\n"):
        s = line.strip()
        if not s or s.startswith("prelude") or s == "module":
            continue
        m = IMPORT.match(s)
        if not m:
            break
        out.append(m.group(1))
    return out


LIBRARIES = ("TheoryLayer",)


def trusted(mod):
    return any(mod == L + ".Library" or mod == L + ".Drafts" or mod.startswith(L + ".Books.")
               or mod.startswith(L + ".Drafts.") or mod.startswith(L + ".Examples.") for L in LIBRARIES)


def proof(mod):
    return any(mod == L + ".Proofs" or mod.startswith(L + ".Proofs.") for L in LIBRARIES)


def main_module(mod):
    return any(mod == L + ".Main" for L in LIBRARIES)


def mathlib(mod):
    return mod == "Mathlib" or mod.startswith("Mathlib.")


FROZEN_PATHS = set(line.split()[1] for line in open(os.path.join(ROOT, "FROZEN.sha256")) if line.strip()) \
    if os.path.exists(os.path.join(ROOT, "FROZEN.sha256")) else set()
mods = {}
for dp, _, fs in os.walk(SRC):
    for f in fs:
        if f.endswith(".lean"):
            p = os.path.join(dp, f)
            mods[os.path.relpath(p, SRC)[:-5].replace(os.sep, ".")] = p
errors = []
for mod, path in sorted(mods.items()):
    imps = header_imports(path)
    if trusted(mod):
        errors += ["import rule: trusted %s imports %s" % (mod, i) for i in imps if not (mathlib(i) or trusted(i))]
    if ".Books." in mod or ".Drafts." in mod:
        errors += ["import rule: book %s imports the example file %s" % (mod, i) for i in imps if ".Examples." in i]
    if main_module(mod):
        errors += ["import rule: %s imports %s" % (mod, i) for i in imps
                   if not (i.endswith(".Library") and trusted(i) or proof(i))]
    elif not proof(mod):
        errors += ["import rule: %s uses proof code %s" % (mod, i) for i in imps if proof(i)]
    body = strip_comments(open(path, encoding="utf-8").read())
    if trusted(mod):
        if re.search(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)*(theorem|lemma|example)\b", body, re.M):
            errors.append("separation: trusted %s contains a theorem, lemma or example; proofs belong in proof files" % mod)
        if re.search(r"(?<![\w.])by(?![\w.])", body):
            errors.append("separation: trusted %s contains a tactic proof (`by`)" % mod)
        if os.path.relpath(path, ROOT) not in FROZEN_PATHS:
            for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
                                 r"(?:scoped\s+|local\s+)?(?:def|abbrev|instance)\b", body, re.M):
                if "noncomputable" not in m.group(0):
                    errors.append("noncomputable: trusted %s declares `%s` without `noncomputable`"
                                  % (mod, m.group(0).strip()))
    errors += ["gap: %s contains `%s`" % (mod, kw) for kw in ("sorry", "admit") if re.search(r"\b%s\b" % kw, body)]
    if re.search(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(axiom|opaque)\b", body, re.M):
        errors.append("gap: %s declares an axiom or opaque constant" % mod)
# frozen books: FROZEN.sha256 lists files which must not change (lines "<sha256>  <path>")
import hashlib
frozen = os.path.join(ROOT, "FROZEN.sha256")
if os.path.exists(frozen):
    for line in open(frozen):
        if line.strip():
            h, path = line.split()
            got = hashlib.sha256(open(os.path.join(ROOT, path), "rb").read()).hexdigest()
            if got != h:
                errors.append("frozen file changed: %s" % path)
print("checked %d modules (%d trusted)" % (len(mods), sum(trusted(m) for m in mods)))
EXPECTED = " ".join("'%s' depends on axioms: [propext, Classical.choice, Quot.sound]" % t
                    for t in ("TheoryLayer.claims", "TheoryLayer.examples"))
r = subprocess.run(["lake", "env", "lean", os.path.join(ROOT, "scripts", "Axioms.lean")],
                   cwd=ROOT, capture_output=True, text=True)
out = " ".join(r.stdout.split())
print(out)
if r.returncode != 0 or out != EXPECTED:
    errors.append("#print axioms: expected exactly\n  %s" % EXPECTED)
for e in errors:
    print("FAIL", e)
print("OK" if not errors else "%d problem(s)" % len(errors))
sys.exit(1 if errors else 0)
