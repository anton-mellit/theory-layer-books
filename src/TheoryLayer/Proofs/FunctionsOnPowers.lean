import Mathlib
import TheoryLayer.Books.FunctionsOnPowers
import TheoryLayer.Proofs.FunctionsOnGroups
import TheoryLayer.Proofs.FunctionsOnPowers.Group
import TheoryLayer.Proofs.FunctionsOnPowers.Smooth
import TheoryLayer.Proofs.FunctionsOnPowers.Square

/-!
# Proofs for the book `TheoryLayer.Books.FunctionsOnPowers`

Untrusted proof code. The book assumes the claims of the book `FunctionsOnGroups`; they are provided from their proofs
(`TheoryLayer.Proofs.FunctionsOnGroups.claims`).

The power `G^V` of a closed group of matrices is Mathlib's product `PGrp hG hc V = V → Grp hG hc` of copies of the
locally compact Hausdorff group `Grp hG hc` (helper `FunctionsOnPowers/Group.lean`; the book's topology of `G^V` is the
product topology). It is a locally compact, Hausdorff, second countable group, and the product `haarP` of the Haar
measures of the factors is a Haar measure on it.

* **Existence**: the integral for `haarP` is a Haar integral of the book (`isHaarIntegralP`).
* **Uniqueness**: a Haar integral of the book is a positive linear functional on `C_c(G^V, ℝ)`, invariant under left
  translation, hence (Riesz–Markov–Kakutani and uniqueness of Haar measure, `FunctionsOnPowers/Measure.lean`) a
  positive multiple of the integral for `haarP` (`exists_eq_mul_haarP`). Two of them differ by the quotient of their
  factors.

The helpers `FunctionsOnPowers/Smooth.lean` and `FunctionsOnPowers/Square.lean` (smooth and square-integrable
functions on `G^V`, slices) serve the proofs for the book `ArchimedeanDiscreteSeries`.
-/

namespace TheoryLayer.Proofs.FunctionsOnPowers

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields

/-- **The power of a closed group of matrices has a Haar integral.** -/
theorem haarIntegralOnPowerExists [TheoryLayer.FunctionsOnGroups.Claims] :
    TheoryLayer.FunctionsOnPowers.HaarIntegralOnPowerExists := by
  intro N I _ V _ G hG hc
  exact ⟨haarIntegralP hG hc V, isHaarIntegralP hG hc V⟩

/-- **Any two Haar integrals on the power of a closed group of matrices differ by a positive factor.** -/
theorem haarIntegralOnPowerUnique [TheoryLayer.FunctionsOnGroups.Claims] :
    TheoryLayer.FunctionsOnPowers.HaarIntegralOnPowerUnique := by
  intro N I _ V _ G hG hc H H' hH hH'
  obtain ⟨a, ha, hHa⟩ := exists_eq_mul_haarP hG hc V hH
  obtain ⟨b, hb, hHb⟩ := exists_eq_mul_haarP hG hc V hH'
  refine ⟨(realEquiv N.R).symm (b / a), ?_, fun φ => ?_⟩
  · refine (lt_def _ _).2 ?_
    have := (map_lt_map_iff (realEquiv N.R).symm).2 (div_pos hb ha)
    rwa [map_zero] at this
  · apply (realEquiv N.R).injective
    show realEquiv N.R (H' φ) = realEquiv N.R ((realEquiv N.R).symm (b / a) * H φ)
    rw [map_mul, OrderRingIso.apply_symm_apply, hHa, hHb]
    field_simp

/-- **The claims of the book `TheoryLayer.Books.FunctionsOnPowers`**, with the claims of the book
`FunctionsOnGroups` (which it assumes) from their proofs. -/
theorem claims : TheoryLayer.FunctionsOnPowers.Claims :=
  haveI : TheoryLayer.FunctionsOnGroups.Claims := TheoryLayer.Proofs.FunctionsOnGroups.claims
  { functionsOnGroups := TheoryLayer.Proofs.FunctionsOnGroups.claims
    haarIntegralOnPowerExists := haarIntegralOnPowerExists
    haarIntegralOnPowerUnique := haarIntegralOnPowerUnique }

end TheoryLayer.Proofs.FunctionsOnPowers
