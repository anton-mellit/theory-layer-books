# TheoryLayer: books of mathematics to trust, with proofs checked by machine

This repository is a library of **books**. A book is a Lean file of definitions and statements written to be read and
trusted by a mathematician. What a book does not prove, it *claims*. The proofs of the claims are separate, untrusted
code, checked by Lean and not meant to be read. The rules are in [PROTOCOL.md](PROTOCOL.md).

The books are written without Mathlib: each introduces its objects by their characteristic properties, starting from
logic and numbers. They go from sets, fields, linear algebra, topology and calculus through groups, the unitary group,
representations, Lie algebras and highest weight theory to functions on groups of matrices, the discrete series of
`U(p,q)`, algebraic numbers, number fields, finite adeles and automorphic forms.

**This is work in progress.** Some books are drafts whose claims are not proved yet, and their statements are under
review; see below. Contributions are welcome: new books, corrections of statements, and proofs of claims, following
[PROTOCOL.md](PROTOCOL.md).

## What is here

| path | what it is |
|---|---|
| `src/TheoryLayer/Books/` | **The books.** All their claims are proved. Each imports only earlier books and ends with a class `Claims`. |
| `src/TheoryLayer/Drafts/` | **The draft books.** Same rules, but their claims are not (all) proved yet, so they are not in the catalogue. |
| `src/TheoryLayer/Examples/` | Examples: what the definitions of a book give in cases known independently. |
| `src/TheoryLayer/Library.lean` | **The catalogue**: the class `TheoryLayer.Claims` of all claims of the books, and `TheoryLayer.Examples`. |
| `src/TheoryLayer/Main.lean` | **The theorems**: `TheoryLayer.claims : TheoryLayer.Claims` and `TheoryLayer.examples`. |
| `src/TheoryLayer/Proofs/` | The proofs, using Mathlib. Not meant to be read. |
| `src/TheoryLayer/Proofs/Imported/Compact/` | Files of the compact edition of the Lean proof of the Riemann hypothesis ([lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`, folder `grh-compact/`), used by the proofs of `HighestWeight` and `DiscreteSeries`, unchanged except for their import lines; see `PROVENANCE.tsv` and `NOTICE`. |
| `scripts/check_claims.py` | Checks the rules of the protocol on the built library. |

The library has three roots: `TheoryLayer` (the books, the catalogue and the proofs of the catalogue),
`TheoryLayer.Drafts` (the draft books) and `TheoryLayer.Proofs.Drafts` (the proofs of draft books which build).

## What is proved and what is not

**Proved.** Every claim of every book in `Books/` is proved: `TheoryLayer.claims : TheoryLayer.Claims` in
`Main.lean`, checked by Lean from the three standard axioms only. Likewise every example (`TheoryLayer.examples`); there
are no open examples.

| books | status |
|---|---|
| `Logic`, `TopologicalGroups`, `Series` | no claims (definitions only) |
| `Numbers`, `Sets`, `Fields`, `LinearAlgebra`, `Determinants`, `Rings`, `Topology`, `Calculus`, `Manifolds`, `ExpLog`, `Arithmetic`, `AlgebraicNumbers`, `NumberFields`, `Groups`, `UnitaryGroup`, `Representations`, `LieAlgebra`, `FunctionsOnGroups`, `FunctionsOnPowers` | all claims proved, from Mathlib |
| `HighestWeight` | all claims proved; the proof also uses the compact edition (Schur modules, branching) |

**Not proved.** The draft books in `Drafts/`:

| draft | what is proved | what is not |
|---|---|---|
| `DiscreteSeries` | its first claims (`Claims1`: `U(p,q)` is a closed group of matrices and a real form, with the claims of the books it assumes); they are in the catalogue | **all its main claims**, which are under review: realization by Schmid's equations, bounded solutions with two compact types, reproducing a bounded solution, cuspidality and weighted decay of type kernels. Several rest on deep results from the literature (Harish-Chandra, Yamashita, Miličić). |
| `ArchimedeanDiscreteSeries` | — (its claims include those of `DiscreteSeries`) | all its claims; its proofs, written for the previous version of `DiscreteSeries`, are not built. Its conjecture: existence for the gap `2` at every place. |
| `FiniteAdeles` | all its claims, **from Borel's finiteness theorem** for principal congruence subgroups, taken as a hypothesis (`BorelFinitenessPrincipal` in `Proofs/FiniteAdeles/Groups.lean`); built through `TheoryLayer.Proofs.Drafts` | Borel's finiteness theorem |
| `AutomorphicForms` | — | all its claims; its proofs (from Borel's theorem and the claims of `ArchimedeanDiscreteSeries`) are not built. Its conjecture: finite dimension of the bounded invariant functions of archimedean type. |

**Proofs kept for later use.** The previous version of `DiscreteSeries` claimed existence of solutions for the gap
`16 n²` and the kernel and the reproducing formula for square-integrable solutions for the gap `2000 n³`. These are
not claims of any book now; their statements are kept as proof code (`Proofs/DiscreteSeries/OldStatements.lean`), and
their proofs still build, as material for the new claims.

## Building and checking

Toolchain: Lean v4.35.0 (`lean-toolchain`), Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```
lake exe cache get                 # Mathlib's compiled files
lake build                         # Lean checks every proof
python3 scripts/check_claims.py    # the rules of the protocol
```

The check verifies that books import no proof code, that there is no `sorry`, `admit`, `axiom` or `opaque` in `src/`,
that books contain no proofs, and that Lean's `#print axioms` reports exactly `propext`, `Classical.choice` and
`Quot.sound` for `TheoryLayer.claims` and `TheoryLayer.examples`.

## Use of AI

🤖 Most of this repository was written by an AI system (Claude, by Anthropic), working under the direction of Anton
Mellit. The books were drafted by Claude under the owner's direction and revised on his instructions; their proofs
were written by Claude and are checked by Lean only. The files under `src/TheoryLayer/Proofs/Imported/Compact/` are
the work of the authors of the compact edition; see `NOTICE`.

## Licence

Apache License 2.0; see `LICENSE` and `NOTICE`. The files imported from the compact edition are Copyright 2026
Anthropic, PBC, under the same licence; everything else is Copyright 2026 Anton Mellit.
