# Protocol: a library of trusted books, with untrusted proofs

This repository is organised as a library of **books**. Each book is a trusted, human-controlled file of definitions,
statements and our own reasoning; what it does not prove, it claims. The proofs of the claims live in untrusted code,
which may come from anywhere: our own work, or material moved from other projects. A reader who wants to know what has
been proved reads only the books.

## Layout

```
src/TheoryLayer/Books/<Name>.lean     TRUSTED: one book. Imports earlier books only (no Mathlib).
src/TheoryLayer/Drafts/<Name>.lean    TRUSTED: a draft book: a book whose claims are not proved yet. Not in the
                                      catalogue; checked through the root `TheoryLayer.Drafts`.
src/TheoryLayer/Examples/<Name>.lean  TRUSTED: the examples of book <Name>, as statements.
src/TheoryLayer/Library.lean          TRUSTED: the catalogue. Collects the claims in `TheoryLayer.Claims`, the examples
                                      in `TheoryLayer.Examples`.
src/TheoryLayer/Proofs/<Name>…        UNTRUSTED: the proofs of book <Name>'s claims; moved code under
                                      `Proofs/Imported/<Version>/`.
src/TheoryLayer/Proofs.lean           UNTRUSTED: assembles `TheoryLayer.Proofs.claims` and `.examples`.
src/TheoryLayer/Main.lean             USER-FACING: `theorem claims : TheoryLayer.Claims` and `theorem examples`.
src/TheoryLayer.lean                  the library's root for Lake: it only imports `TheoryLayer.Main`.
```

## A book

A book `<Name>` lives in namespace `TheoryLayer.<Name>`. Everything it does not prove is a `variable` hypothesis; at the end the
hypotheses are collected in the structure `TheoryLayer.<Name>.Claims`, and the book's results follow from it.

```lean
import TheoryLayer.Books.Background              -- an earlier book

namespace TheoryLayer.Heights

/-- A statement we do not prove here, written out in full. -/
def Bound : Prop := ∀ x : ℝ, 1 ≤ x → …

section
variable (bg : Background.Claims) (bound : Bound)
include bg bound            -- needed: Lean 4 drops a hypothesis used only inside a proof

/-- Our own reasoning, from the hypotheses and the earlier book's results. -/
theorem step : … := … (Background.Claims.someResult bg) …
end

/-- Everything this book claims and does not prove. -/
structure Claims : Prop where
  bound : Bound

/-- A result of this book, from its claims and those of the books it builds on. -/
theorem Claims.main (bg : Background.Claims) (c : Claims) : … := step bg c.bound

end TheoryLayer.Heights
```

- **Later books build on earlier ones.** A book imports earlier books, uses their definitions, and uses their results
  by taking their `Claims` as hypotheses. It never imports proof code.
- **A long book** may be split into `src/TheoryLayer/Books/<Name>/*.lean`, with `src/TheoryLayer/Books/<Name>.lean` as its last file
  (the one that defines `Claims`). The same rules apply to every file.

## The catalogue and the user-facing theorem

`src/TheoryLayer/Library.lean` lists the books: one field per book, and the final results derived from all claims.

```lean
import TheoryLayer.Books.Background
import TheoryLayer.Books.Heights

namespace TheoryLayer

/-- All claims of the library. -/
structure Claims : Prop where
  background : Background.Claims
  heights : Heights.Claims

theorem Claims.riemannHypothesis (c : Claims) : RiemannHypothesis := …

end TheoryLayer
```

`src/TheoryLayer/Main.lean` contains exactly `theorem claims : TheoryLayer.Claims := TheoryLayer.Proofs.claims` and
the corresponding theorem `examples`. Adding a book means: a new file
in `Books/`, a new field in `TheoryLayer.Claims`, a new folder in `Proofs/`, and a new component in `TheoryLayer.Proofs.claims`.

## Rules

- **Books and the catalogue are human-controlled.**
  - Only the owner changes them, or approves the exact change. An agent may propose text in `proposals/`, never edit
    them directly.
  - Each change is a commit of its own, naming who approved it.
  - They must be readable: docstrings in mathematical language, definitions written out directly, no tactic-generated
    definitions.
  - **They may state conjectures**: statements which are formulated but neither claimed nor proved, collected in a
    structure `Conjectures` of the book. Conjectures are not part of `Claims` or of the catalogue.
  - **They contain no proofs.** A book states definitions and claims; every proof, however short, is in a proof file.
    The checker rejects `theorem`, `lemma`, `example` and tactic proofs (`by`) in books.
- **Proof code is never used, except in `Main`.**
  - No book and no catalogue file imports anything under `TheoryLayer.Proofs`.
  - Proof code is organised by the book it proves (`Proofs/<Name>/`, exporting `TheoryLayer.Proofs.<Name>.claims :
    TheoryLayer.<Name>.Claims`), and `Proofs.lean` assembles the components.
  - Proof modules may import each other and any book.

- **Proof code only proves.** It may define anything it needs, but it cannot change what a claim means. It adapts to
  the books, never the other way round.

## Examples

Examples test the statements of the books. An example says what a book's definitions give in a special case where the
answer is known independently: a small group, a degenerate dimension, a known object, or a non-example (an object which
must *not* satisfy a definition, such as a cut-off function for an equation). A definition which passes its examples is
more likely to mean what it is meant to mean; a counterexample found by anyone becomes an example once the definition
is corrected.

```
src/<L>/Examples/<Name>.lean          TRUSTED: the examples of book <Name>, as statements; structure `<Name>.Examples`.
src/<L>/Proofs/Examples/<Name>.lean   UNTRUSTED: their proofs.
```

- **Statements are readable, proofs are not**, exactly as for books: an example file has docstrings in mathematical
  language and contains no proofs; it imports books and other example files only.
- **The one difference from a book: an example provides nothing reusable.** No book imports an example file, and no
  claim or definition of a book depends on one; examples only test.
- An example file may assume the claims of the books it tests (as a `variable` instance), like a book.
- The catalogue `Library.lean` collects the examples in a structure `Examples`, one field per example file, next to
  `Claims`. `Main.lean` proves both: `theorem claims : Claims` and `theorem examples : Examples` (for the claims
  proved by `claims`).
- An example which is stated but not proved yet goes in a structure `OpenExamples` of the example file, outside
  `Examples`, like a conjecture.
- Examples are not claims: nothing depends on them. A false example means that a book (or the example) must be
  corrected by the owner, never that a proof adapts.

## Moving code into `Proofs/`

1. **The claim first.** The statement it proves exists in a book, approved by the owner.
2. **Choose the source.**
   - Pick the version and the declarations.
   - Measure the closure with our dependency analysis (complexity counted over the project's declarations only), and
     prefer the smallest; the compact edition is usually smallest.
3. **Copy** into `src/TheoryLayer/Proofs/Imported/<Version>/`, keeping relative paths, and change only what is needed:
   - the module prefix (`Lib.X` → `TheoryLayer.Proofs.Imported.Compact.Lib.X`);
   - a namespace wrapper, to avoid clashes between versions;
   - porting the original from Lean v4.33.1 and Mathlib v4.33.1.

   Record every change in `PROVENANCE.tsv`, with the source commit and path.
4. **Connect:** in `Proofs/<Name>/`, prove the book's claims from the moved code (translations between their notions
   and ours belong there too).
5. **Check and commit.**
   - `python3 scripts/check_claims.py` must pass after `lake build`.
   - The commit names the source version, commit and declarations, and updates `PROVENANCE.tsv` and `NOTICE`.

**Licences.**
- *Readable* and *compact* are Apache 2.0 (Copyright 2026 Anthropic, PBC): moved files keep their headers, and `NOTICE`
  carries the attribution.
- *Original* was published **without a licence**: we may study it, but copying its code needs the owner's decision
  first.

## The checks (`scripts/check_claims.py`)

1. **Imports.**
   - Trusted modules (`TheoryLayer.Books.*`, `TheoryLayer.Examples.*`, `TheoryLayer.Library`) import only trusted
     modules.
   - Only `TheoryLayer.Main` and proof modules import proof modules.
   - `TheoryLayer.Main` imports only `TheoryLayer.Library` and `TheoryLayer.Proofs*`.
2. **No gaps:** no `sorry`, `admit`, `axiom` or `opaque` anywhere in `src/`.
   **Separation:** no `theorem`, `lemma`, `example` or tactic proof (`by`) in a book, an example file or the catalogue.
   **Frozen books:** a file listed in `FROZEN.sha256` (with its SHA-256), if there is one, has not changed.
   **No generated code:** every `def`, `abbrev` and `instance` of a trusted module is marked `noncomputable`.
3. **Axioms:** `#print axioms TheoryLayer.claims` and `#print axioms TheoryLayer.examples` (`scripts/Axioms.lean`)
   report exactly `propext`, `Classical.choice` and `Quot.sound`.
