import Mathlib
import TheoryLayer.Drafts.FiniteAdeles
import TheoryLayer.Proofs.Rings
import TheoryLayer.Proofs.NumberFields
import TheoryLayer.Proofs.FiniteAdeles.Basic
import TheoryLayer.Proofs.FiniteAdeles.Operations
import TheoryLayer.Proofs.FiniteAdeles.Ring
import TheoryLayer.Proofs.FiniteAdeles.Groups
import TheoryLayer.Proofs.FiniteAdeles.Profinite

/-!
# Proofs for the book `TheoryLayer.Drafts.FiniteAdeles`

Untrusted proof code. The book assumes the claims of the books `NumberFields` and `Rings`; they are provided from
their proofs (`TheoryLayer.Proofs.NumberFields.claims`, `TheoryLayer.Proofs.Rings.claims`).

The book's finite adeles are compatible families of residue classes `x n = a_n + n O_E`, the inverse limit
`lim_n E / n O_E`. The ring structure is proved directly on this inverse limit (no completions are needed):

* `TheoryLayer.Proofs.FiniteAdeles.Basic`: `O_E` as a Mathlib subring, denominators, `⋂ₙ n O_E = 0`, the arithmetic
  of residue classes, and `adele_ext` (two adeles with a common point in each residue class are equal);
* `TheoryLayer.Proofs.FiniteAdeles.Operations`: **the first claims** (`claims1`): the diagonal embedding, sums,
  negatives, products (with a common denominator `D`, the modulus `M = n D`), conjugation;
* `TheoryLayer.Proofs.FiniteAdeles.Ring`: **the second claim** (`claims2`, the ring axioms by common points),
  `adeleOfRingHom`, and conjugation as an involutive ring homomorphism;
* `TheoryLayer.Proofs.FiniteAdeles.Groups`: bridges to Mathlib's matrices (`adeleOfHom`, `conjHom`, `adj`,
  `mem_adelicUnitaryGroup_iff`), integral adeles and congruences, and the claims `adelicGroup`,
  `rationalPointsAdelic`, `principalCongruenceOpenCompact`, `doubleCosetsFinite`;
* `TheoryLayer.Proofs.FiniteAdeles.Profinite`: **the bridge to Mathlib's profinite completion**: the integral adeles
  `Ô_E` are `lim_n 𝓞 K ⧸ (n)` (`intAdelesEquiv`, a ring isomorphism), and the finite adeles are the localization of
  `Ô_E` at the non-zero integers (`isLocalization`), i.e. `𝔸_{E,f} = Ô_E ⊗_ℤ ℚ`; also `ringOfIntegersEquiv`
  (`O_E ≃+* 𝓞 K`).

**One gap**: Borel's finiteness of class numbers `G(F) \ G(𝔸_{F,f}) / K(n)` for the unitary group of a non-degenerate
Hermitian form over a CM field (stated as `BorelFinitenessPrincipal`). It is not in Mathlib, and the compact edition
has it only for the positive-definite standard form. `claims_of` derives the claims of the book from it; the book
joins the catalogue once it is proved.
-/

namespace TheoryLayer.Proofs.FiniteAdeles

/-- **The claims of the book `TheoryLayer.Drafts.FiniteAdeles`, from Borel's finiteness theorem** for the principal
congruence subgroups (`BorelFinitenessPrincipal`), under the book's assumptions (the claims of the books
`NumberFields` and `Rings`). No `sorry`. -/
theorem claims_of (hB : @BorelFinitenessPrincipal claims2 TheoryLayer.Proofs.Rings.claims1) :
    TheoryLayer.FiniteAdeles.Claims :=
  { claims2, TheoryLayer.Proofs.Rings.claims with
    adeleOfRingHom := fun N => @adeleOfRingHom claims1 N
    adelicGroup := fun N => @adelicGroup claims2 TheoryLayer.Proofs.Rings.claims1 N
    rationalPointsAdelic := fun N => @rationalPointsAdelic claims2 TheoryLayer.Proofs.Rings.claims1 N
    principalCongruenceOpenCompact := fun N =>
      @principalCongruenceOpenCompact claims2 TheoryLayer.Proofs.Rings.claims1 N
    doubleCosetsFinite := fun N => @doubleCosetsFinite claims2 TheoryLayer.Proofs.Rings.claims1 hB N }


end TheoryLayer.Proofs.FiniteAdeles
