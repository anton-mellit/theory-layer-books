import Mathlib
import TheoryLayer.Proofs.Examples.U11
import TheoryLayer.Proofs.Examples.Regularity
import TheoryLayer.Proofs.FunctionsOnGroups

/-!
# The rank-one vanishing theorem, for a scalar function

Untrusted proof code, a helper of `TheoryLayer.Proofs.Examples.BoundedSupport`.

Let `φ : U(1,1) → ℂ` have right derivatives `DA`, `DB` in the directions `A₀ = ½ (E₁₂ + E₂₁)` and
`B₀ = −(i/2)(E₁₂ − E₂₁)`, with `DB` continuous, satisfying `DA + i DB = 0` (that is, `R₁₂ φ = 0`), covariant for the
character `k ↦ k₁ᵃ k₂ᵇ` of the diagonal subgroup, and vanishing where `|g₁₁|² > c`. Then `φ = 0` (`eq_zero`).

The proof: `ψ = φ · uᵃ · d̄⁻ᵇ` (`u = g₁₁`, `d = g₂₂`) is invariant under right multiplication by diagonal
matrices (`psi_eq`), hence `ψ(g) = h(w/u)` for a function `h` on the unit disk (`h_pi`). Near each point of the disk,
`τ ↦ ψ(g₀ exp(Re τ A₀) exp(Im τ B₀))` has a complex derivative at `0` (`Regularity.hasFDerivAt_of_partial`, with the
continuity of `DB`; the equation makes the real derivative complex linear), and so has `τ ↦ w/u` of that curve, with
non-zero derivative; so `h` is complex differentiable (`Regularity.hasDerivAt_of_comp`). It vanishes near the boundary
of the disk, hence everywhere (identity theorem).
-/

namespace TheoryLayer.Proofs.Examples.Core

open TheoryLayer.Numbers (NumberSystem Arithmetic)
open TheoryLayer.Sets (Elem Subset)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul neg)
open TheoryLayer.DiscreteSeries (unitaryPQ Idx)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product
  toMatrix_identity)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix exp_eq)
open TheoryLayer.Proofs.DiscreteSeries (mem_unitaryPQ_iff)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp mat isInducing_mat IsClosedMatrix)
open TheoryLayer.Proofs.Examples.U11
open scoped _root_.Topology

set_option linter.unusedSectionVars false

/-- The book's integer `1`. -/
local notation "𝟏" => TheoryLayer.Numbers.Arithmetic.one

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} [TheoryLayer.Sets.Finite (Ix N)]

/-- The matrix of Mathlib of an element of `U(1,1)`. -/
noncomputable def Mg (g : Elem (unitaryPQ N 𝟏 𝟏)) : Matrix (Ix N) (Ix N) ℂ := toMatrix N g.val

theorem eqs_Mg (g : Elem (unitaryPQ N 𝟏 𝟏)) : Eqs (Mg g) :=
  (eqs_iff _).1 ((mem_unitaryPQ_iff g.val).1 g.mem)

theorem Elem_ext {g g' : Elem (unitaryPQ N 𝟏 𝟏)} (h : Mg g = Mg g') : g = g' :=
  TheoryLayer.Proofs.Fields.Elem.ext' (toMatrix_injective N h)

section Curve

variable (hG : IsMatrixGroup (unitaryPQ N 𝟏 𝟏))

theorem Mg_rightMove (g : Elem (unitaryPQ N 𝟏 𝟏)) (X : Ix N → Ix N → N.C) (hX : lieAlgebra (unitaryPQ N 𝟏 𝟏) X)
    (t : N.R) : Mg (rightMove hG g X hX t) = Mg g * NormedSpace.exp ((realEquiv N.R t) • toMatrix N X) := by
  show toMatrix N (product g.val (TheoryLayer.LieAlgebra.exp X t)) = _
  rw [toMatrix_product, exp_eq]
  rfl

/-- The curve `τ ↦ g₀ exp(Re τ A₀) exp(Im τ B₀)`. -/
noncomputable def Φ (g₀ : Elem (unitaryPQ N 𝟏 𝟏)) (τ : ℂ) : Elem (unitaryPQ N 𝟏 𝟏) :=
  rightMove hG (rightMove hG g₀ A₀ lie_A₀ ((realEquiv N.R).symm τ.re)) B₀ lie_B₀ ((realEquiv N.R).symm τ.im)

theorem Mg_Φ (g₀ : Elem (unitaryPQ N 𝟏 𝟏)) (τ : ℂ) :
    Mg (Φ hG g₀ τ) = Mg g₀ * NormedSpace.exp (τ.re • Am) * NormedSpace.exp (τ.im • Bm) := by
  unfold Φ
  rw [Mg_rightMove, Mg_rightMove, toMatrix_A₀, toMatrix_B₀, OrderRingIso.apply_symm_apply,
    OrderRingIso.apply_symm_apply]

theorem Φ_zero (g₀ : Elem (unitaryPQ N 𝟏 𝟏)) : Φ hG g₀ 0 = g₀ := by
  apply Elem_ext
  rw [Mg_Φ]
  simp

/-- Moving along `B₀` from `Φ τ`. -/
theorem Φ_im (g₀ : Elem (unitaryPQ N 𝟏 𝟏)) (τ : ℂ) (s : ℝ) :
    Φ hG g₀ ⟨τ.re, s⟩ = rightMove hG (Φ hG g₀ τ) B₀ lie_B₀ ((realEquiv N.R).symm (s - τ.im)) := by
  apply Elem_ext
  rw [Mg_rightMove, Mg_Φ, Mg_Φ, toMatrix_B₀, OrderRingIso.apply_symm_apply, Matrix.mul_assoc (Mg g₀ * _),
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl Bm).smul_left _).smul_right _), ← add_smul]
  simp

/-- Moving along `A₀` from `g₀`. -/
theorem Φ_re (g₀ : Elem (unitaryPQ N 𝟏 𝟏)) (s : ℝ) :
    Φ hG g₀ (s : ℂ) = rightMove hG g₀ A₀ lie_A₀ ((realEquiv N.R).symm s) := by
  apply Elem_ext
  rw [Mg_rightMove, Mg_Φ, toMatrix_A₀, OrderRingIso.apply_symm_apply]
  simp

end Curve

section Strict

open scoped Matrix.Norms.Operator

/-- An entry of a matrix, as a continuous real linear map. -/
noncomputable def entryCLM (r s : Ix N) : Matrix (Ix N) (Ix N) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M r s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem entryCLM_apply (r s : Ix N) (M : Matrix (Ix N) (Ix N) ℂ) : entryCLM r s M = M r s := rfl

/-- **The strict derivative of the curve at `0`**: `τ ↦ G₀ (Re τ A₀ + Im τ B₀)`. -/
theorem hasStrictFDerivAt_curve (G₀ : Matrix (Ix N) (Ix N) ℂ) :
    ∃ L : ℂ →L[ℝ] Matrix (Ix N) (Ix N) ℂ,
      HasStrictFDerivAt (fun τ : ℂ => G₀ * NormedSpace.exp (τ.re • Am) * NormedSpace.exp (τ.im • Bm)) L 0 ∧
      ∀ τ : ℂ, L τ = G₀ * (τ.re • Am + τ.im • Bm) := by
  have hA := (hasStrictDerivAt_exp_smul_const (Am : Matrix (Ix N) (Ix N) ℂ) (0 : ℝ)).hasStrictFDerivAt.comp
    (0 : ℂ) (by simpa using Complex.reCLM.hasStrictFDerivAt (x := (0 : ℂ)))
  have hB := (hasStrictDerivAt_exp_smul_const (Bm : Matrix (Ix N) (Ix N) ℂ) (0 : ℝ)).hasStrictFDerivAt.comp
    (0 : ℂ) (by simpa using Complex.imCLM.hasStrictFDerivAt (x := (0 : ℂ)))
  have h := (hA.const_mul G₀).mul' hB
  refine ⟨_, h, fun τ => ?_⟩
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.zero_re, Complex.zero_im, zero_smul,
    NormedSpace.exp_zero, one_mul, MulOpposite.op_one, one_smul, mul_one]
  change G₀ * (τ.im • Bm) + G₀ * (τ.re • Am) = _
  rw [Matrix.mul_add, add_comm]

/-- `Re τ α + Im τ β = τ α` when `α + i β = 0`. -/
theorem comb {α β : ℂ} (h : α + Complex.I * β = 0) (τ : ℂ) : (τ.re : ℂ) * α + (τ.im : ℂ) * β = τ * α := by
  have hβ : β = Complex.I * α := by linear_combination -(Complex.I * h) + β * Complex.I_mul_I
  rw [hβ]
  conv_rhs => rw [← Complex.re_add_im τ]
  ring

/-- **The entries `u`, `w` of the curve have complex strict derivatives at `0`.** -/
theorem hasStrictDerivAt_col1 (G₀ : Matrix (Ix N) (Ix N) ℂ) (r : Ix N) :
    HasStrictDerivAt (fun τ : ℂ => (G₀ * NormedSpace.exp (τ.re • Am) * NormedSpace.exp (τ.im • Bm) :
      Matrix (Ix N) (Ix N) ℂ) r e₁) ((G₀ * Am : Matrix (Ix N) (Ix N) ℂ) r e₁) 0 := by
  obtain ⟨L, hL, hLv⟩ := hasStrictFDerivAt_curve G₀
  have h := (entryCLM r e₁).hasStrictFDerivAt.comp (0 : ℂ) hL
  refine TheoryLayer.Proofs.Examples.Regularity.hasStrictDerivAt_of_hasStrictFDerivAt_real h fun τ => ?_
  change (L τ) r e₁ = _
  rw [hLv τ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.real_smul]
  exact comb (mulAB_col1 G₀ r) τ

/-- **The conjugate of the entry `d` of the curve has a complex derivative at `0`.** -/
theorem hasDerivAt_conj22 (G₀ : Matrix (Ix N) (Ix N) ℂ) :
    HasDerivAt (fun τ : ℂ => star ((G₀ * NormedSpace.exp (τ.re • Am) * NormedSpace.exp (τ.im • Bm) :
      Matrix (Ix N) (Ix N) ℂ) e₂ e₂)) (star ((G₀ * Am : Matrix (Ix N) (Ix N) ℂ) e₂ e₂)) 0 := by
  obtain ⟨L, hL, hLv⟩ := hasStrictFDerivAt_curve G₀
  have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (entryCLM e₂ e₂)).hasStrictFDerivAt.comp (0 : ℂ) hL
  refine TheoryLayer.Proofs.Examples.Regularity.hasDerivAt_of_hasFDerivAt_real h.hasFDerivAt fun τ => ?_
  change (starRingEnd ℂ) ((L τ) e₂ e₂) = _
  rw [hLv τ, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.real_smul]
  rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  exact comb (mulAB_22 G₀) τ

/-- The curve is continuous at `0`. -/
theorem continuousAt_curve (G₀ : Matrix (Ix N) (Ix N) ℂ) :
    ContinuousAt (fun τ : ℂ => G₀ * NormedSpace.exp (τ.re • Am) * NormedSpace.exp (τ.im • Bm)) 0 := by
  obtain ⟨L, hL, -⟩ := hasStrictFDerivAt_curve G₀
  exact hL.continuousAt

end Strict

section Continuity

variable (hG : IsMatrixGroup (unitaryPQ N 𝟏 𝟏)) (hc : IsClosedMatrix (unitaryPQ N 𝟏 𝟏))

theorem continuousAt_Φ (g₀ : Elem (unitaryPQ N 𝟏 𝟏)) :
    ContinuousAt (fun τ : ℂ => (show Grp hG hc from Φ hG g₀ τ)) 0 := by
  rw [(isInducing_mat hG hc).continuousAt_iff]
  have : (mat hG hc ∘ fun τ : ℂ => (show Grp hG hc from Φ hG g₀ τ)) =
      fun τ : ℂ => Mg g₀ * NormedSpace.exp (τ.re • Am) * NormedSpace.exp (τ.im • Bm) :=
    funext fun τ => Mg_Φ hG g₀ τ
  rw [this]
  exact continuousAt_curve (Mg g₀)

end Continuity

/-! ## The vanishing theorem -/

section Main

variable (hG : IsMatrixGroup (unitaryPQ N 𝟏 𝟏)) (hc : IsClosedMatrix (unitaryPQ N 𝟏 𝟏))

/-- **The hypotheses on the scalar function `φ`**: right derivatives `DA`, `DB` in the directions `A₀`, `B₀`, the
second continuous; the equation `DA + i DB = 0`; covariance for the character `k ↦ k₁ᵃ k₂ᵇ`; vanishing where
`|g₁₁|² > c`. -/
structure Hyp (a b : ℤ) (φ DA DB : Elem (unitaryPQ N 𝟏 𝟏) → ℂ) (c : ℝ) : Prop where
  hA : ∀ g, HasDerivAt (fun x : ℝ => φ (rightMove hG g A₀ lie_A₀ ((realEquiv N.R).symm x))) (DA g) 0
  hB : ∀ g, HasDerivAt (fun x : ℝ => φ (rightMove hG g B₀ lie_B₀ ((realEquiv N.R).symm x))) (DB g) 0
  hBc : Continuous (fun g : Grp hG hc => DB g)
  heq : ∀ g, DA g + Complex.I * DB g = 0
  hcov : ∀ g g' k : Elem (unitaryPQ N 𝟏 𝟏), g'.val = product g.val k.val → Mg k e₂ e₁ = 0 → Mg k e₁ e₂ = 0 →
    Mg k e₁ e₁ ^ a * Mg k e₂ e₂ ^ b * φ g' = φ g
  hsupp : ∀ g, c < Complex.normSq (Mg g e₁ e₁) → φ g = 0

/-- `ψ = φ · uᵃ · d̄⁻ᵇ`. -/
noncomputable def ψ (a b : ℤ) (φ : Elem (unitaryPQ N 𝟏 𝟏) → ℂ) (g : Elem (unitaryPQ N 𝟏 𝟏)) : ℂ :=
  φ g * Mg g e₁ e₁ ^ a * star (Mg g e₂ e₂) ^ (-b)

variable {hG hc} {a b : ℤ} {φ DA DB : Elem (unitaryPQ N 𝟏 𝟏) → ℂ} {c : ℝ}

/-- **`ψ` is invariant under right multiplication by diagonal matrices**: it depends only on `w/u`. -/
theorem psi_eq (H : Hyp hG hc a b φ DA DB c) (g g' : Elem (unitaryPQ N 𝟏 𝟏))
    (hpi : Mg g' e₂ e₁ * Mg g e₁ e₁ = Mg g e₂ e₁ * Mg g' e₁ e₁) : ψ a b φ g' = ψ a b φ g := by
  obtain ⟨hinv, hmem, h1, -⟩ := hG.inv_mem g.val g.mem
  let k : Elem (unitaryPQ N 𝟏 𝟏) := ⟨product hinv g'.val, hG.mul_mem _ _ hmem g'.mem⟩
  have hk : g'.val = product g.val k.val := by
    apply toMatrix_injective N
    show toMatrix N g'.val = toMatrix N (product g.val (product hinv g'.val))
    rw [toMatrix_product, toMatrix_product, ← Matrix.mul_assoc, ← toMatrix_product, h1, toMatrix_identity,
      Matrix.one_mul]
  have hK : Mg g' = Mg g * Mg k := by
    unfold Mg
    rw [hk, toMatrix_product]
  have h21 : Mg k e₂ e₁ = 0 := k21_eq_zero (eqs_Mg g) (by rw [← hK]; exact hpi)
  obtain ⟨h12, -, hn2⟩ := (eqs_Mg k).diag_of_21 h21
  have hcov := H.hcov g g' k hk h21 h12
  have hu : Mg g' e₁ e₁ = Mg g e₁ e₁ * Mg k e₁ e₁ := by rw [hK]; exact mul_diag_11 _ _ h21
  have hd : Mg g' e₂ e₂ = Mg g e₂ e₂ * Mg k e₂ e₂ := by rw [hK]; exact mul_diag_22 _ _ h12
  have hs : star (Mg k e₂ e₂) = (Mg k e₂ e₂)⁻¹ := eq_inv_of_mul_eq_one_left hn2
  unfold ψ
  rw [hu, hd, star_mul', hs, mul_zpow, mul_zpow, inv_zpow', neg_neg, ← hcov]
  ring

/-- The point `s(z)` of `U(1,1)`, for `|z| < 1`. -/
noncomputable def secE (z : ℂ) (hz : Complex.normSq z < 1) : Elem (unitaryPQ N 𝟏 𝟏) :=
  ⟨ofMatrix N (secM z), (mem_unitaryPQ_iff _).2 ((eqs_iff _).2 (by rw [toMatrix_ofMatrix]; exact eqs_secM hz))⟩

theorem Mg_secE (z : ℂ) (hz : Complex.normSq z < 1) : Mg (secE (N := N) z hz) = secM z := toMatrix_ofMatrix N _

/-- The function `h` on the unit disk with `ψ(g) = h(w/u)`. -/
noncomputable def hfun (N : NumberSystem) [TheoryLayer.Sets.Finite (Ix N)] (a b : ℤ)
    (φ : Elem (unitaryPQ N 𝟏 𝟏) → ℂ) (z : ℂ) : ℂ :=
  if hz : Complex.normSq z < 1 then ψ a b φ (secE z hz) else 0

theorem h_pi (H : Hyp hG hc a b φ DA DB c) (g : Elem (unitaryPQ N 𝟏 𝟏)) :
    hfun N a b φ (Mg g e₂ e₁ / Mg g e₁ e₁) = ψ a b φ g := by
  have hz := (eqs_Mg g).normSq_pi_lt
  rw [hfun, dif_pos hz]
  apply psi_eq H
  have hs := pi_secM (N := N) hz
  have hs0 := (eqs_secM (N := N) hz).u_ne
  have hu0 := (eqs_Mg g).u_ne
  rw [Mg_secE]
  rw [div_eq_iff hs0] at hs
  rw [hs]
  field_simp

theorem normSq_lt_one_iff (z : ℂ) : Complex.normSq z < 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.normSq_eq_norm_sq]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; nlinarith [norm_nonneg z]

/-- **`φ` along the curve has a complex derivative at `0`.** -/
theorem hasDerivAt_phi (H : Hyp hG hc a b φ DA DB c) (g₀ : Elem (unitaryPQ N 𝟏 𝟏)) :
    HasDerivAt (fun τ => φ (Φ hG g₀ τ)) (DA g₀) 0 := by
  have hp : ∀ᶠ τ in 𝓝 (0 : ℂ), HasDerivAt (fun s : ℝ => φ (Φ hG g₀ ⟨τ.re, s⟩)) (DB (Φ hG g₀ τ)) τ.im := by
    refine Filter.Eventually.of_forall fun τ => ?_
    have h1 := H.hB (Φ hG g₀ τ)
    have h2 : HasDerivAt (fun s : ℝ => s - τ.im) 1 τ.im := (hasDerivAt_id _).sub_const _
    have h3 := h1.scomp_of_eq τ.im h2 (by simp)
    rw [one_smul] at h3
    convert h3 using 1
    funext s
    simp only [Function.comp_apply]
    rw [Φ_im]
  have hpc : ContinuousAt (fun τ => DB (Φ hG g₀ τ)) 0 :=
    (H.hBc.continuousAt).comp (continuousAt_Φ hG hc g₀)
  have hq : HasDerivAt (fun s : ℝ => φ (Φ hG g₀ (s : ℂ))) (DA g₀) 0 := by
    simp only [Φ_re]
    exact H.hA g₀
  have hpart := TheoryLayer.Proofs.Examples.Regularity.hasFDerivAt_of_partial
    (F := fun τ => φ (Φ hG g₀ τ)) hp hpc hq
  refine TheoryLayer.Proofs.Examples.Regularity.hasDerivAt_of_hasFDerivAt_real hpart fun τ => ?_
  simp only [Φ_zero]
  exact TheoryLayer.Proofs.Examples.Regularity.reim_eq_mul (H.heq g₀) τ

/-- **`h` is complex differentiable on the unit disk.** -/
theorem differentiableAt_h (H : Hyp hG hc a b φ DA DB c) (z₀ : ℂ) (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (hfun N a b φ) z₀ := by
  have hz : Complex.normSq z₀ < 1 := (normSq_lt_one_iff z₀).2 hz₀
  set g₀ := secE (N := N) z₀ hz with hg₀
  set G₀ := Mg g₀ with hG₀
  have hE := eqs_Mg g₀
  have hu0 : G₀ e₁ e₁ ≠ 0 := hE.u_ne
  have hd0 : star (G₀ e₂ e₂) ≠ 0 := star_ne_zero.2 hE.d_ne
  have hcurve : ∀ τ, Mg (Φ hG g₀ τ) = G₀ * NormedSpace.exp (τ.re • Am) * NormedSpace.exp (τ.im • Bm) :=
    fun τ => Mg_Φ hG g₀ τ
  -- the map `τ ↦ w/u` along the curve
  have hzf : HasStrictDerivAt (fun τ => Mg (Φ hG g₀ τ) e₂ e₁ / Mg (Φ hG g₀ τ) e₁ e₁)
      (((G₀ * (Am : Matrix (Ix N) (Ix N) ℂ)) e₂ e₁ * G₀ e₁ e₁ - G₀ e₂ e₁ * (G₀ * (Am : Matrix (Ix N) (Ix N) ℂ)) e₁ e₁) / G₀ e₁ e₁ ^ 2) 0 := by
    simp only [hcurve]
    have h := (hasStrictDerivAt_col1 G₀ e₂).div (hasStrictDerivAt_col1 G₀ e₁) (by simpa using hu0)
    simp only [Complex.zero_re, Complex.zero_im, zero_smul, NormedSpace.exp_zero, mul_one] at h
    exact h
  have hz0 : ((G₀ * (Am : Matrix (Ix N) (Ix N) ℂ)) e₂ e₁ * G₀ e₁ e₁ - G₀ e₂ e₁ * (G₀ * (Am : Matrix (Ix N) (Ix N) ℂ)) e₁ e₁) / G₀ e₁ e₁ ^ 2 ≠ 0 := by
    rw [mul_apply', mul_apply']
    simp only [Am_11, Am_21, mul_zero, zero_add]
    have := hE.det_ne
    refine div_ne_zero ?_ (pow_ne_zero 2 hu0)
    intro h0
    apply this
    linear_combination 2 * h0
  -- `ψ` along the curve
  have hF : HasDerivAt (fun τ => ψ a b φ (Φ hG g₀ τ))
      (DA g₀ * G₀ e₁ e₁ ^ a * star (G₀ e₂ e₂) ^ (-b) +
        φ (Φ hG g₀ 0) * ((a : ℂ) * G₀ e₁ e₁ ^ (a - 1) * (G₀ * (Am : Matrix (Ix N) (Ix N) ℂ)) e₁ e₁) * star (G₀ e₂ e₂) ^ (-b) +
        φ (Φ hG g₀ 0) * G₀ e₁ e₁ ^ a *
          (((-b : ℤ) : ℂ) * star (G₀ e₂ e₂) ^ (-b - 1) * star ((G₀ * (Am : Matrix (Ix N) (Ix N) ℂ)) e₂ e₂))) 0 := by
    have hφ := hasDerivAt_phi H g₀
    have hu := (hasDerivAt_zpow a (G₀ e₁ e₁) (Or.inl hu0)).comp_of_eq (0 : ℂ)
      (hasStrictDerivAt_col1 G₀ e₁).hasDerivAt (by simp)
    have hd := (hasDerivAt_zpow (-b) (star (G₀ e₂ e₂)) (Or.inl hd0)).comp_of_eq (0 : ℂ)
      (hasDerivAt_conj22 G₀) (by simp)
    have h := (hφ.mul hu).mul hd
    simp only [Function.comp_apply, Pi.mul_apply, Complex.zero_re, Complex.zero_im, zero_smul,
      NormedSpace.exp_zero, mul_one] at h
    unfold ψ
    simp only [hcurve]
    convert h using 1
    all_goals first | rfl | ring
  have key := TheoryLayer.Proofs.Examples.Regularity.hasDerivAt_of_comp hzf hz0 hF
    (fun τ => h_pi H (Φ hG g₀ τ))
  have hz0' : Mg (Φ hG g₀ 0) e₂ e₁ / Mg (Φ hG g₀ 0) e₁ e₁ = z₀ := by
    rw [Φ_zero, hg₀, Mg_secE]
    exact pi_secM hz
  rw [hz0'] at key
  exact key.differentiableAt

/-- **`h` vanishes near a point of the disk close to the boundary.** -/
theorem h_eventually_zero (H : Hyp hG hc a b φ DA DB c) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, hfun N a b φ =ᶠ[𝓝 z₀] 0 := by
  set ρ : ℝ := Real.sqrt (1 - 1 / (|c| + 2)) with hρ
  have hc2 : 0 < |c| + 2 := by positivity
  have hq : 1 / (|c| + 2) < 1 := by
    rw [div_lt_one hc2]; linarith [abs_nonneg c]
  have hq0 : 0 < 1 / (|c| + 2) := by positivity
  have hn : Complex.normSq (ρ : ℂ) = 1 - 1 / (|c| + 2) := by
    rw [Complex.normSq_ofReal, hρ, Real.mul_self_sqrt (by linarith)]
  have hz : Complex.normSq (ρ : ℂ) < 1 := by rw [hn]; linarith
  refine ⟨ρ, (normSq_lt_one_iff _).1 hz, ?_⟩
  have hcont : ContinuousAt (fun z : ℂ => Complex.normSq z) (ρ : ℂ) := Complex.continuous_normSq.continuousAt
  have hev1 : ∀ᶠ z in 𝓝 (ρ : ℂ), Complex.normSq z < 1 := hcont.eventually_lt continuousAt_const hz
  have hcont2 : ContinuousAt (fun z : ℂ => (1 - Complex.normSq z)⁻¹) (ρ : ℂ) :=
    (continuousAt_const.sub hcont).inv₀ (by show 1 - Complex.normSq (ρ : ℂ) ≠ 0; rw [hn]; linarith)
  have hev2 : ∀ᶠ z in 𝓝 (ρ : ℂ), c < (1 - Complex.normSq z)⁻¹ := by
    refine continuousAt_const.eventually_lt hcont2 ?_
    show c < (1 - Complex.normSq (ρ : ℂ))⁻¹
    rw [hn, sub_sub_cancel, one_div, inv_inv]
    linarith [le_abs_self c]
  filter_upwards [hev1, hev2] with z hz1 hz2
  rw [hfun, dif_pos hz1, Pi.zero_apply, ψ]
  rw [H.hsupp _ (by rw [Mg_secE, normSq_secM_11 hz1]; exact hz2)]
  ring

/-- **The vanishing theorem**: under the hypotheses `Hyp`, `φ = 0`. -/
theorem eq_zero (H : Hyp hG hc a b φ DA DB c) (g : Elem (unitaryPQ N 𝟏 𝟏)) : φ g = 0 := by
  obtain ⟨z₀, hz₀, hev⟩ := h_eventually_zero H
  have hall := TheoryLayer.Proofs.Examples.Regularity.eq_zero_of_differentiable_ball
    (fun z hz => differentiableAt_h H z hz) hz₀ hev
  have h1 := h_pi H g
  rw [hall _ ((normSq_lt_one_iff _).1 (eqs_Mg g).normSq_pi_lt), ψ] at h1
  have hu := zpow_ne_zero a (eqs_Mg g).u_ne
  have hd := zpow_ne_zero (-b) (star_ne_zero.2 (eqs_Mg g).d_ne)
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 hu
  · exact absurd h2 hd

end Main

end TheoryLayer.Proofs.Examples.Core
