import Mathlib
import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Proofs.FunctionsOnGroups.Haar

/-!
# Uniqueness of the Haar integral on a closed group of matrices

Untrusted proof code. Two Haar integrals `H`, `H'` (of the book) on a closed group of matrices `G` differ by a positive
factor.

Route: on the locally compact Hausdorff group `Grp hG hc` of `FunctionsOnGroups/Haar.lean`, a Haar integral `H` gives
a positive linear functional `Λ` on `C_c(G, ℝ)` (`posFun`). The Riesz–Markov–Kakutani theorem (`RealRMK.rieszMeasure`)
gives a regular measure `μ` with `∫ f dμ = Λ f`. Translating `μ` by `g` gives a regular measure with the same
integrals (left invariance of `H`), so it is `μ` (`Measure.ext_of_integral_eq_on_compactlySupported`): `μ` is left
invariant. Mathlib's uniqueness of left invariant measures
(`integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport`) compares `μ` with the Haar measure `haarG`:
`H = a · ∫ · d haarG` and `H' = b · ∫ · d haarG`, with `a, b > 0` since `H` and `H'` are not always `0`. So
`H' = (b / a) H`.
-/

namespace TheoryLayer.Proofs.FunctionsOnGroups

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup TestFunction IsHaarIntegral)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported

section Unique

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

/-- A continuous function with compact support of Mathlib, as a test function of the book. -/
noncomputable def toTest (f : C_c(Grp hG hc, ℝ)) : TestFunction N G :=
  ⟨_, isTestFunction_of hG hc f f.continuous f.hasCompactSupport⟩

/-- A test function of the book, as a continuous function with compact support of Mathlib. -/
noncomputable def ofTest (φ : TestFunction N G) : C_c(Grp hG hc, ℝ) :=
  ⟨⟨rf hG hc φ.val, continuous_testFunction hG hc φ⟩, hasCompactSupport_testFunction hG hc φ⟩

theorem toTest_ofTest (φ : TestFunction N G) : toTest hG hc (ofTest hG hc φ) = φ := by
  apply Elem.ext'
  funext g
  show (realEquiv N.R).symm (realEquiv N.R (φ.val g)) = φ.val g
  simp

/-- The positive linear functional on `C_c(G, ℝ)` of a Haar integral. -/
noncomputable def posFun {H : TestFunction N G → N.R} (hH : IsHaarIntegral H) : C_c(Grp hG hc, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => realEquiv N.R (H (toTest hG hc f))
      map_add' := fun f f' => by
        rw [hH.add (toTest hG hc f) (toTest hG hc f') (toTest hG hc (f + f')) (fun g => by
          show (realEquiv N.R).symm (f g + f' g) = _
          exact map_add (realEquiv N.R).symm _ _)]
        exact map_add (realEquiv N.R) _ _
      map_smul' := fun c f => by
        rw [hH.smul ((realEquiv N.R).symm c) (toTest hG hc f) (toTest hG hc (c • f)) (fun g => by
          show (realEquiv N.R).symm (c * f g) = _
          exact map_mul (realEquiv N.R).symm _ _)]
        show realEquiv N.R ((realEquiv N.R).symm c * _) = c * _
        rw [map_mul, OrderRingIso.apply_symm_apply] }
    (fun f hf => by
      show 0 ≤ realEquiv N.R (H (toTest hG hc f))
      have h0 := hH.positive (toTest hG hc f) (fun g => by
        refine (le_def _ _).2 ?_
        have := (map_le_map_iff (realEquiv N.R).symm).2 (show (0 : ℝ) ≤ f g from hf g)
        rw [map_zero] at this
        exact this)
      have := (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 h0)
      have z : realEquiv N.R Arithmetic.zero = 0 := map_zero _
      rwa [z] at this)

theorem posFun_apply {H : TestFunction N G → N.R} (hH : IsHaarIntegral H) (f : C_c(Grp hG hc, ℝ)) :
    posFun hG hc hH f = realEquiv N.R (H (toTest hG hc f)) := rfl

/-- The Riesz measure of a Haar integral is left invariant. -/
theorem isMulLeftInvariant_rieszMeasure {H : TestFunction N G → N.R} (hH : IsHaarIntegral H) :
    (RealRMK.rieszMeasure (posFun hG hc hH)).IsMulLeftInvariant := by
  set μ := RealRMK.rieszMeasure (posFun hG hc hH)
  refine ⟨fun g => ?_⟩
  have hreg : (Measure.map (Homeomorph.mulLeft g) μ).Regular := Measure.Regular.map _
  have e : (Measure.map (g * ·) μ) = Measure.map (Homeomorph.mulLeft g) μ := rfl
  rw [e]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  show ∫ x, f x ∂Measure.map (Homeomorph.mulLeft g).toMeasurableEquiv μ = _
  rw [integral_map_equiv (Homeomorph.mulLeft g).toMeasurableEquiv]
  let f' : C_c(Grp hG hc, ℝ) :=
    ⟨⟨fun x => f (g * x), f.continuous.comp (Homeomorph.mulLeft g).continuous⟩,
      f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g)⟩
  show ∫ x, f' x ∂μ = ∫ x, f x ∂μ
  rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure, posFun_apply, posFun_apply]
  congr 1
  exact hH.leftInvariant (g : Elem G) (toTest hG hc f) (toTest hG hc f') (fun x hx => rfl)

/-- **A Haar integral is a multiple of the integral for the Haar measure** `haarG`, by a positive factor. -/
theorem exists_eq_mul_haar {H : TestFunction N G → N.R} (hH : IsHaarIntegral H) :
    ∃ a : ℝ, 0 < a ∧ ∀ φ : TestFunction N G, realEquiv N.R (H φ) = a * ∫ g, rf hG hc φ.val g ∂haarG hG hc := by
  set μ := RealRMK.rieszMeasure (posFun hG hc hH)
  have := isMulLeftInvariant_rieszMeasure hG hc hH
  have key : ∀ φ : TestFunction N G, realEquiv N.R (H φ) =
      (haarScalarFactor μ (haarG hG hc) : ℝ) * ∫ g, rf hG hc φ.val g ∂haarG hG hc := by
    intro φ
    have h1 : ∫ x, ofTest hG hc φ x ∂RealRMK.rieszMeasure (posFun hG hc hH) =
        ∫ x, ofTest hG hc φ x ∂(haarScalarFactor μ (haarG hG hc) • haarG hG hc) :=
      integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ (haarG hG hc)
        (ofTest hG hc φ).continuous (ofTest hG hc φ).hasCompactSupport
    rw [integral_smul_nnreal_measure, RealRMK.integral_rieszMeasure, posFun_apply, toTest_ofTest] at h1
    rw [h1, NNReal.smul_def, smul_eq_mul]
    rfl
  refine ⟨_, ?_, key⟩
  rcases (haarScalarFactor μ (haarG hG hc)).coe_nonneg.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨φ, hφ⟩ := hH.nonzero
    apply hφ
    have := key φ
    rw [← h, zero_mul] at this
    rw [← (realEquiv N.R).symm_apply_apply (H φ), this, map_zero]
    rfl

include hG hc in
/-- **Two Haar integrals differ by a positive factor.** -/
theorem haarIntegral_unique {H H' : TestFunction N G → N.R} (hH : IsHaarIntegral H) (hH' : IsHaarIntegral H') :
    ∃ c : N.R, TheoryLayer.Numbers.Order.lt Arithmetic.zero c ∧ ∀ φ, H' φ = Arithmetic.mul c (H φ) := by
  obtain ⟨a, ha, hHa⟩ := exists_eq_mul_haar hG hc hH
  obtain ⟨b, hb, hHb⟩ := exists_eq_mul_haar hG hc hH'
  refine ⟨(realEquiv N.R).symm (b / a), ?_, fun φ => ?_⟩
  · refine (lt_def _ _).2 ?_
    have := (map_lt_map_iff (realEquiv N.R).symm).2 (div_pos hb ha)
    rwa [map_zero] at this
  · apply (realEquiv N.R).injective
    show realEquiv N.R (H' φ) = realEquiv N.R ((realEquiv N.R).symm (b / a) * H φ)
    rw [map_mul, OrderRingIso.apply_symm_apply, hHa, hHb]
    field_simp

end Unique

/-- **Any two Haar integrals on a closed group of matrices differ by a positive factor.** The assumption
`[LieAlgebra.Claims]` is not used; it is there because the book states the claim in its section which assumes it. -/
@[nolint unusedArguments]
theorem haarIntegralUnique [TheoryLayer.LieAlgebra.Claims] :
    ∀ (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] (G : Subset (TheoryLayer.LinearAlgebra.Matrix N.C I I)),
      IsMatrixGroup G → TheoryLayer.FunctionsOnGroups.IsClosedSet G →
      ∀ H H' : TestFunction N G → N.R, IsHaarIntegral H → IsHaarIntegral H' →
        ∃ c : N.R, TheoryLayer.Numbers.Order.lt Arithmetic.zero c ∧ ∀ φ, H' φ = Arithmetic.mul c (H φ) := by
  intro N I _ G hG hc H H' hH hH'
  exact haarIntegral_unique hG hc hH hH'

end TheoryLayer.Proofs.FunctionsOnGroups
