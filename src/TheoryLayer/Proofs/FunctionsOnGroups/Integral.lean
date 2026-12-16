import Mathlib
import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Proofs.FunctionsOnGroups.Haar
import TheoryLayer.Proofs.FunctionsOnGroups.HaarUnique

/-!
# Integrals of complex functions (helper for `TheoryLayer.Proofs.FunctionsOnGroups`)

Untrusted proof code. About the book's `IsIntegral H u z`: `u` is continuous and is approximated by test functions
in the `L¹` sense, and `z` is the limit of the integrals of the approximations.

* **The bridge** (`isIntegral_iff`, `continuous_complexMap_iff`): `IsIntegral` restated with Mathlib's topology, real
  and complex numbers.
* **The integral is unique** (`isIntegral_unique`, and the claim `integralAtMostOne`). Two approximations
  `φ = φ₁ + i φ₂` and `φ' = φ₁' + i φ₂'` of `u` satisfy `|φ − φ'| ≤ |u − φ| + |u − φ'|`; since `u` is continuous, the
  test function `|φ − φ'|` splits as `min(|φ − φ'|, |u − φ|) + (|φ − φ'| − min(|φ − φ'|, |u − φ|))`, the first part
  below `|u − φ|` and the second below `|u − φ'|`. So `|∫ φ − ∫ φ'| ≤ ∫ |φ − φ'| ≤ 2 ε`.
* **A continuous integrable `u` has its Mathlib integral as integral** (`isIntegral_of_integrable`): if
  `H = a · ∫ · d haarG` (`exists_eq_mul_haar`) and `u` is integrable for `haarG`, then `u` has the integral
  `a · ∫ u d haarG`, by density of continuous functions with compact support in `L¹`. With uniqueness:
  `exists_isIntegral_iff`.
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnGroups

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup TestFunction IsHaarIntegral IsIntegral IsTestFunction)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.Topology2 (complexMap realEquiv_normSq_sub)
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_apply)
open TheoryLayer.Proofs.LieAlgebra (le_iff lt_iff)
open MeasureTheory
open scoped CompactlySupported

set_option linter.unusedSectionVars false

/-! ## The book's integral, in terms of Mathlib's real and complex numbers -/

section Bridge

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}

/-- The complex number `a + i b` of Mathlib, for real numbers `a`, `b` of the book. -/
def cpx (a b : N.R) : ℂ := ⟨realEquiv N.R a, realEquiv N.R b⟩

theorem complexMap_mk (a b : N.R) : complexMap N.R ⟨a, b⟩ = cpx a b := rfl

theorem realEquiv_pos_iff (ε : N.R) : TheoryLayer.Numbers.Order.lt Arithmetic.zero ε ↔ 0 < realEquiv N.R ε := by
  rw [lt_iff]
  rw [show realEquiv N.R Arithmetic.zero = 0 from map_zero (realEquiv N.R)]

/-- **The book's integral in Mathlib's numbers.** -/
theorem isIntegral_iff (H : TestFunction N G → N.R) (u : Elem G → N.C) (z : N.C) :
    IsIntegral H u z ↔ (let _ := TheoryLayer.FunctionsOnGroups.groupSpace G
                        let _ := TheoryLayer.Topology.complexSpace N
                        TheoryLayer.Topology.Continuous u) ∧ ∀ ε : ℝ, 0 < ε → ∃ φ₁ φ₂ : TestFunction N G,
      (∀ ψ : TestFunction N G, (∀ g, 0 ≤ realEquiv N.R (ψ.val g) ∧
          realEquiv N.R (ψ.val g) ≤ dist (complexMap N.R (u g)) (cpx (φ₁.val g) (φ₂.val g))) →
        realEquiv N.R (H ψ) ≤ ε) ∧
      dist (complexMap N.R z) (cpx (H φ₁) (H φ₂)) ≤ ε := by
  refine and_congr Iff.rfl ?_
  -- the pointwise condition on `ψ`
  have hψ : ∀ (φ₁ φ₂ ψ : TestFunction N G),
      (∀ g, (TheoryLayer.Numbers.Order.lt Arithmetic.zero (ψ.val g) ∨ Arithmetic.zero = ψ.val g) ∧
        (TheoryLayer.Numbers.Order.lt (Arithmetic.mul (ψ.val g) (ψ.val g))
            (TheoryLayer.Numbers.Complex.normSq (Arithmetic.add (u g) (Arithmetic.neg ⟨φ₁.val g, φ₂.val g⟩))) ∨
          Arithmetic.mul (ψ.val g) (ψ.val g) =
            TheoryLayer.Numbers.Complex.normSq (Arithmetic.add (u g) (Arithmetic.neg ⟨φ₁.val g, φ₂.val g⟩)))) ↔
      (∀ g, 0 ≤ realEquiv N.R (ψ.val g) ∧
          realEquiv N.R (ψ.val g) ≤ dist (complexMap N.R (u g)) (cpx (φ₁.val g) (φ₂.val g))) := by
    intro φ₁ φ₂ ψ
    refine forall_congr' fun g => ?_
    rw [le_iff, le_iff, realEquiv_normSq_sub, complexMap_mk,
      show realEquiv N.R Arithmetic.zero = 0 from map_zero (realEquiv N.R),
      show realEquiv N.R (Arithmetic.mul (ψ.val g) (ψ.val g)) = realEquiv N.R (ψ.val g) ^ 2 by
        rw [sq]; exact map_mul (realEquiv N.R) _ _]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, (sq_le_sq₀ h0 dist_nonneg).1 h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, (sq_le_sq₀ h0 dist_nonneg).2 h1⟩
  have hz : ∀ (φ₁ φ₂ : TestFunction N G) (ε : N.R), 0 < realEquiv N.R ε →
      (((TheoryLayer.Numbers.Order.lt
          (TheoryLayer.Numbers.Complex.normSq (Arithmetic.add z (Arithmetic.neg ⟨H φ₁, H φ₂⟩)))
          (Arithmetic.mul ε ε)) ∨
        TheoryLayer.Numbers.Complex.normSq (Arithmetic.add z (Arithmetic.neg ⟨H φ₁, H φ₂⟩)) =
          Arithmetic.mul ε ε) ↔
      dist (complexMap N.R z) (cpx (H φ₁) (H φ₂)) ≤ realEquiv N.R ε) := by
    intro φ₁ φ₂ ε hε
    rw [le_iff, realEquiv_normSq_sub, complexMap_mk,
      show realEquiv N.R (Arithmetic.mul ε ε) = realEquiv N.R ε ^ 2 by
        rw [sq]; exact map_mul (realEquiv N.R) _ _]
    exact sq_le_sq₀ dist_nonneg hε.le
  constructor
  · intro h ε hε
    obtain ⟨φ₁, φ₂, h1, h2⟩ := h ((realEquiv N.R).symm ε) ((realEquiv_pos_iff _).2 (by simpa using hε))
    refine ⟨φ₁, φ₂, fun ψ hψ' => ?_, ?_⟩
    · have := (le_iff _ _).1 (h1 ψ ((hψ φ₁ φ₂ ψ).2 hψ'))
      simpa using this
    · have := (hz φ₁ φ₂ _ (by simpa using hε)).1 h2
      simpa using this
  · intro h ε hε
    obtain ⟨φ₁, φ₂, h1, h2⟩ := h (realEquiv N.R ε) ((realEquiv_pos_iff _).1 hε)
    refine ⟨φ₁, φ₂, fun ψ hψ' => ?_, (hz φ₁ φ₂ ε ((realEquiv_pos_iff _).1 hε)).2 h2⟩
    exact (le_iff _ _).2 (h1 ψ ((hψ φ₁ φ₂ ψ).1 hψ'))

/-- The book's continuity of a complex function on `G` is Mathlib's continuity of `complexMap ∘ u`. -/
theorem continuous_complexMap_iff (hG : IsMatrixGroup G) (hc : IsClosedMatrix G) (u : Elem G → N.C) :
    (let _ := TheoryLayer.FunctionsOnGroups.groupSpace G
     let _ := TheoryLayer.Topology.complexSpace N
     TheoryLayer.Topology.Continuous u) ↔ Continuous fun g : Grp hG hc => complexMap N.R (u g) := by
  change @TheoryLayer.Topology.Continuous (Elem G) N.C (TheoryLayer.FunctionsOnGroups.groupSpace G)
    (TheoryLayer.Topology.complexSpace N) u ↔ _
  rw [@TheoryLayer.Proofs.Topology1.continuous_iff _ _ (TheoryLayer.FunctionsOnGroups.groupSpace G)
    (TheoryLayer.Topology.complexSpace N), TheoryLayer.Proofs.Topology2.toMathlib_complexSpace]
  exact continuous_induced_rng

end Bridge

/-! ## The integral is unique -/

section Unique

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

theorem cpx_eq (a b : N.R) : cpx a b = (realEquiv N.R a : ℂ) + (realEquiv N.R b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [cpx]

/-- The complex function `φ₁ + i φ₂` of two test functions, on the group of Mathlib. -/
def cfun (φ₁ φ₂ : TestFunction N G) (g : Grp hG hc) : ℂ := cpx (φ₁.val g) (φ₂.val g)

theorem cfun_eq (φ₁ φ₂ : TestFunction N G) :
    cfun hG hc φ₁ φ₂ = fun g => (rf hG hc φ₁.val g : ℂ) + (rf hG hc φ₂.val g : ℂ) * Complex.I :=
  funext fun _ => cpx_eq _ _

theorem continuous_cfun (φ₁ φ₂ : TestFunction N G) : Continuous (cfun hG hc φ₁ φ₂) := by
  rw [cfun_eq]
  exact (Complex.continuous_ofReal.comp (continuous_testFunction hG hc φ₁)).add
    ((Complex.continuous_ofReal.comp (continuous_testFunction hG hc φ₂)).mul continuous_const)

theorem hasCompactSupport_cfun (φ₁ φ₂ : TestFunction N G) : HasCompactSupport (cfun hG hc φ₁ φ₂) := by
  rw [cfun_eq]
  exact ((hasCompactSupport_testFunction hG hc φ₁).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).add
    (((hasCompactSupport_testFunction hG hc φ₂).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right)

theorem integrable_cfun (φ₁ φ₂ : TestFunction N G) : Integrable (cfun hG hc φ₁ φ₂) (haarG hG hc) :=
  (continuous_cfun hG hc φ₁ φ₂).integrable_of_hasCompactSupport (hasCompactSupport_cfun hG hc φ₁ φ₂)

theorem integral_cfun (φ₁ φ₂ : TestFunction N G) :
    ∫ g, cfun hG hc φ₁ φ₂ g ∂haarG hG hc =
      ((∫ g, rf hG hc φ₁.val g ∂haarG hG hc : ℝ) : ℂ) + ((∫ g, rf hG hc φ₂.val g ∂haarG hG hc : ℝ) : ℂ) * Complex.I := by
  rw [cfun_eq, integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  · exact (integrable_testFunction hG hc φ₁).ofReal
  · exact (integrable_testFunction hG hc φ₂).ofReal.mul_const _

/-- The pair of the integrals of two test functions, for a Haar integral `a · ∫ · d haarG`. -/
theorem cpx_haar {H : TestFunction N G → N.R} {a : ℝ}
    (hHa : ∀ φ : TestFunction N G, realEquiv N.R (H φ) = a * ∫ g, rf hG hc φ.val g ∂haarG hG hc)
    (φ₁ φ₂ : TestFunction N G) : cpx (H φ₁) (H φ₂) = (a : ℂ) * ∫ g, cfun hG hc φ₁ φ₂ g ∂haarG hG hc := by
  rw [cpx_eq, hHa, hHa, integral_cfun]
  push_cast
  ring

/-- A continuous function with compact support, as a test function, has the integral `a · ∫ f`. -/
theorem haar_toTest {H : TestFunction N G → N.R} {a : ℝ}
    (hHa : ∀ φ : TestFunction N G, realEquiv N.R (H φ) = a * ∫ g, rf hG hc φ.val g ∂haarG hG hc)
    (f : C_c(Grp hG hc, ℝ)) : realEquiv N.R (H (toTest hG hc f)) = a * ∫ g, f g ∂haarG hG hc := by
  rw [hHa]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show realEquiv N.R ((realEquiv N.R).symm (f g)) = f g
  simp

theorem realEquiv_toTest (f : C_c(Grp hG hc, ℝ)) (g : Elem G) :
    realEquiv N.R ((toTest hG hc f).val g) = f g := by
  show realEquiv N.R ((realEquiv N.R).symm (f g)) = f g
  simp

include hG hc in
/-- **The integral is unique.** -/
theorem isIntegral_unique {H : TestFunction N G → N.R} (hH : IsHaarIntegral H) {u : Elem G → N.C} {z z' : N.C}
    (h : IsIntegral H u z) (h' : IsIntegral H u z') : z = z' := by
  obtain ⟨a, ha, hHa⟩ := exists_eq_mul_haar hG hc hH
  rw [isIntegral_iff] at h h'
  have hu := (continuous_complexMap_iff hG hc u).1 h.1
  replace h := h.2
  replace h' := h'.2
  apply TheoryLayer.Proofs.Topology2.complexMap_injective N.R
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨φ₁, φ₂, h1, h2⟩ := h (ε / 4) (by positivity)
  obtain ⟨φ₁', φ₂', h1', h2'⟩ := h' (ε / 4) (by positivity)
  set μ := haarG hG hc
  set U : Grp hG hc → ℂ := fun g => complexMap N.R (u g)
  set V := cfun hG hc φ₁ φ₂
  set V' := cfun hG hc φ₁' φ₂'
  have hV : Continuous V := continuous_cfun hG hc φ₁ φ₂
  have hV' : Continuous V' := continuous_cfun hG hc φ₁' φ₂'
  have hD : HasCompactSupport fun g => ‖V g - V' g‖ :=
    ((hasCompactSupport_cfun hG hc φ₁ φ₂).sub (hasCompactSupport_cfun hG hc φ₁' φ₂')).norm
  have hDc : Continuous fun g => ‖V g - V' g‖ := (hV.sub hV').norm
  -- the two parts of `|φ − φ'|`
  let f₁ : C_c(Grp hG hc, ℝ) := ⟨⟨fun g => min ‖V g - V' g‖ (dist (U g) (V g)), hDc.min (hu.dist hV)⟩,
    hD.mono fun g hg => by
      intro h0
      apply hg
      show min ‖V g - V' g‖ (dist (U g) (V g)) = 0
      rw [show ‖V g - V' g‖ = 0 from h0]
      exact min_eq_left dist_nonneg⟩
  let f₂ : C_c(Grp hG hc, ℝ) := ⟨⟨fun g => ‖V g - V' g‖ - min ‖V g - V' g‖ (dist (U g) (V g)),
    hDc.sub (hDc.min (hu.dist hV))⟩, hD.mono fun g hg => by
      intro h0
      apply hg
      show ‖V g - V' g‖ - min ‖V g - V' g‖ (dist (U g) (V g)) = 0
      rw [show ‖V g - V' g‖ = 0 from h0, min_eq_left dist_nonneg, sub_zero]⟩
  have e1 := h1 (toTest hG hc f₁) fun _ => by
    rw [realEquiv_toTest]
    exact ⟨le_min (norm_nonneg _) dist_nonneg, min_le_right _ _⟩
  have e2 := h1' (toTest hG hc f₂) fun g => by
    rw [realEquiv_toTest]
    refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
    show ‖V g - V' g‖ - min ‖V g - V' g‖ (dist (U g) (V g)) ≤ dist (U g) (V' g)
    have t : ‖V g - V' g‖ ≤ dist (U g) (V g) + dist (U g) (V' g) := by
      rw [← dist_eq_norm]
      exact (dist_triangle (V g) (U g) (V' g)).trans (by rw [dist_comm])
    rcases min_cases ‖V g - V' g‖ (dist (U g) (V g)) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · simp
    · linarith
  rw [haar_toTest hG hc hHa] at e1 e2
  have hint : ∫ g, ‖V g - V' g‖ ∂μ = ∫ g, f₁ g ∂μ + ∫ g, f₂ g ∂μ := by
    have i1 : Integrable (fun g => f₁ g) μ := f₁.continuous.integrable_of_hasCompactSupport f₁.hasCompactSupport
    have i2 : Integrable (fun g => f₂ g) μ := f₂.continuous.integrable_of_hasCompactSupport f₂.hasCompactSupport
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show ‖V g - V' g‖ = min ‖V g - V' g‖ (dist (U g) (V g)) +
      (‖V g - V' g‖ - min ‖V g - V' g‖ (dist (U g) (V g)))
    ring
  have hmid : dist (cpx (H φ₁) (H φ₂)) (cpx (H φ₁') (H φ₂')) ≤ ε / 2 := by
    rw [cpx_haar hG hc hHa, cpx_haar hG hc hHa, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, ← integral_sub (integrable_cfun hG hc φ₁ φ₂) (integrable_cfun hG hc φ₁' φ₂')]
    calc a * ‖∫ g, (V g - V' g) ∂μ‖ ≤ a * ∫ g, ‖V g - V' g‖ ∂μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ha.le
      _ = a * ∫ g, f₁ g ∂μ + a * ∫ g, f₂ g ∂μ := by rw [hint, mul_add]
      _ ≤ ε / 4 + ε / 4 := add_le_add e1 e2
      _ = ε / 2 := by ring
  calc dist (complexMap N.R z) (complexMap N.R z')
      ≤ dist (complexMap N.R z) (cpx (H φ₁) (H φ₂)) + dist (cpx (H φ₁) (H φ₂)) (cpx (H φ₁') (H φ₂')) +
          dist (cpx (H φ₁') (H φ₂')) (complexMap N.R z') := dist_triangle4 _ _ _ _
    _ ≤ ε / 4 + ε / 2 + ε / 4 := by
        refine add_le_add (add_le_add h2 hmid) ?_
        rw [dist_comm]
        exact h2'
    _ = ε := by ring

end Unique

/-! ## A continuous integrable function has its Mathlib integral as integral

The direction needed to establish integrals: if `u` is integrable for the Haar measure, approximate it in `L¹` by a
continuous function with compact support (`Integrable.exists_hasCompactSupport_integral_sub_le`, for the regular
Haar measure on the metrizable, locally compact group). -/

section Exists

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

/-- The group is metrizable (a closed subspace of the space of matrices). -/
theorem metrizableSpace_grp : TopologicalSpace.MetrizableSpace (Grp hG hc) := by
  have := TheoryLayer.Proofs.LinearAlgebra.finite_of_finite I
  have : TopologicalSpace.MetrizableSpace (Matrix I I ℂ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (I → I → ℂ))
  exact (isClosedEmbedding_mat hG hc).isEmbedding.metrizableSpace

/-- The Haar measure `haarG` is regular. -/
instance regular_haarG : (haarG hG hc).Regular := by
  unfold haarG
  infer_instance

/-- **A continuous integrable function has an integral**: for a Haar integral `H = a · ∫ · d haarG`, a continuous
function `u` which is integrable for `haarG` has the integral `a · ∫ u d haarG`. -/
theorem isIntegral_of_integrable {H : TestFunction N G → N.R} {a : ℝ} (ha : 0 < a)
    (hHa : ∀ φ : TestFunction N G, realEquiv N.R (H φ) = a * ∫ g, rf hG hc φ.val g ∂haarG hG hc)
    {u : Elem G → N.C} (hcont : Continuous fun g : Grp hG hc => complexMap N.R (u g))
    (hu : Integrable (fun g : Grp hG hc => complexMap N.R (u g)) (haarG hG hc)) (z : N.C)
    (hz : complexMap N.R z = (a : ℂ) * ∫ g : Grp hG hc, complexMap N.R (u g) ∂haarG hG hc) :
    IsIntegral H u z := by
  have := metrizableSpace_grp hG hc
  rw [isIntegral_iff]
  refine ⟨(continuous_complexMap_iff hG hc u).2 hcont, fun ε hε => ?_⟩
  set μ := haarG hG hc
  set U : Grp hG hc → ℂ := fun g => complexMap N.R (u g)
  obtain ⟨w, hwc, hw, hwcont, hwint⟩ :=
    hu.exists_hasCompactSupport_integral_sub_le (μ := μ) (show 0 < ε / a by positivity)
  let w₁ : C_c(Grp hG hc, ℝ) := ⟨⟨fun g => (w g).re, Complex.continuous_re.comp hwcont⟩,
    hwc.comp_left Complex.zero_re⟩
  let w₂ : C_c(Grp hG hc, ℝ) := ⟨⟨fun g => (w g).im, Complex.continuous_im.comp hwcont⟩,
    hwc.comp_left Complex.zero_im⟩
  have hV : ∀ g : Grp hG hc, cfun hG hc (toTest hG hc w₁) (toTest hG hc w₂) g = w g := by
    intro g
    apply Complex.ext
    · exact realEquiv_toTest hG hc w₁ g
    · exact realEquiv_toTest hG hc w₂ g
  have hbound : a * ∫ g, ‖U g - w g‖ ∂μ ≤ ε := by
    calc a * ∫ g, ‖U g - w g‖ ∂μ ≤ a * (ε / a) := mul_le_mul_of_nonneg_left hw ha.le
      _ = ε := by field_simp
  refine ⟨toTest hG hc w₁, toTest hG hc w₂, fun ψ hψ => ?_, ?_⟩
  · rw [hHa]
    refine le_trans (mul_le_mul_of_nonneg_left (integral_mono (integrable_testFunction hG hc ψ)
      (hu.sub hwint).norm fun g => ?_) ha.le) hbound
    have := (hψ g).2
    rw [show cpx ((toTest hG hc w₁).val g) ((toTest hG hc w₂).val g) = w g from hV g, dist_eq_norm] at this
    exact this
  · rw [hz, cpx_haar hG hc hHa, funext hV, dist_eq_norm, ← mul_sub, ← integral_sub hu hwint, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ha.le) hbound

/-- **The bridge**: for every Haar integral `H` there is `a > 0` with `H = a · ∫ · d haarG`, and then every continuous
function `u` which is integrable for `haarG` has the integral `a · ∫ u d haarG`, and no other. -/
theorem exists_isIntegral_iff {H : TestFunction N G → N.R} (hH : IsHaarIntegral H) :
    ∃ a : ℝ, 0 < a ∧ (∀ φ : TestFunction N G, realEquiv N.R (H φ) = a * ∫ g, rf hG hc φ.val g ∂haarG hG hc) ∧
      ∀ u : Elem G → N.C, Integrable (fun g : Grp hG hc => complexMap N.R (u g)) (haarG hG hc) →
        Continuous (fun g : Grp hG hc => complexMap N.R (u g)) → ∀ z : N.C,
        (IsIntegral H u z ↔ complexMap N.R z = (a : ℂ) * ∫ g : Grp hG hc, complexMap N.R (u g) ∂haarG hG hc) := by
  obtain ⟨a, ha, hHa⟩ := exists_eq_mul_haar hG hc hH
  refine ⟨a, ha, hHa, fun u hu hcont z => ⟨fun h => ?_, isIntegral_of_integrable hG hc ha hHa hcont hu z⟩⟩
  obtain ⟨z₀, hz₀⟩ := TheoryLayer.Proofs.Topology2.complexMap_surjective N.R
    ((a : ℂ) * ∫ g : Grp hG hc, complexMap N.R (u g) ∂haarG hG hc)
  rw [isIntegral_unique hG hc hH h (isIntegral_of_integrable hG hc ha hHa hcont hu z₀ hz₀), hz₀]

end Exists

/-! ## The claim -/

/-- **A function has at most one integral**, for a Haar integral on a closed group of matrices. The assumption
`[LieAlgebra.Claims]` is not used; it is there because the book states the claim in its section which assumes it. -/
@[nolint unusedArguments]
theorem integralAtMostOne [TheoryLayer.LieAlgebra.Claims] : TheoryLayer.FunctionsOnGroups.IntegralAtMostOne := by
  intro N I _ G hG hc H u z z' hH h h'
  exact isIntegral_unique hG hc hH h h'

end TheoryLayer.Proofs.FunctionsOnGroups
