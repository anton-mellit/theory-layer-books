import Mathlib
import TheoryLayer.Examples.DiscreteSeries
import TheoryLayer.Proofs.Examples.DiscreteSeries
import TheoryLayer.Proofs.DiscreteSeries.RealForm
import TheoryLayer.Proofs.FunctionsOnGroups

/-!
# The group `U(1,1)` in terms of Mathlib's matrices

Untrusted proof code, a helper of `TheoryLayer.Proofs.Examples.BoundedSupport`.

* The index set `{1, 2}` of `U(1,1)` has the two elements `e₁`, `e₂` (`ix_cases`); sums over it have two terms.
* `g ∈ U(1,1)` in terms of the entries `u = g₁₁`, `v = g₁₂`, `w = g₂₁`, `d = g₂₂` (`entries_of_mem`, `mem_of_entries`).
* The matrices `A₀ = ½ (E₁₂ + E₂₁)` and `B₀ = −(i/2)(E₁₂ − E₂₁)` lie in the Lie algebra of `U(1,1)`, and
  `E₁₂ = A₀ + i B₀`, `E₂₁ = A₀ + i (−B₀)`.
-/

noncomputable section

namespace TheoryLayer.Proofs.Examples.U11

open TheoryLayer.Numbers (NumberSystem Arithmetic)
open TheoryLayer.Sets (Elem Subset)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul neg)
open TheoryLayer.HighestWeight (Index elementary)
open TheoryLayer.DiscreteSeries (unitaryPQ Idx maxCompact)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product
  toMatrix_identity)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix toMatrix_add toMatrix_smul toMatrix_neg complexHom_imag)
open TheoryLayer.Proofs.DiscreteSeries (signM signM_apply mem_unitaryPQ_iff lieAlgebra_unitaryPQ_iff)

set_option linter.unusedSectionVars false

/-- The book's integer `1`. -/
local notation "𝟏" => TheoryLayer.Numbers.Arithmetic.one

variable {N : NumberSystem}

/-- The index set `{1, 2}` of `U(1,1)`. -/
abbrev Ix (N : NumberSystem) : Type := Idx N 𝟏 𝟏

theorem one_le_two : (1 : N.Z) ≤ 1 + 1 := le_add_of_nonneg_right zero_le_one

/-- The index `1`. -/
def e₁ : Ix N := ⟨𝟏, Or.inr rfl, (le_def _ _).2 one_le_two⟩

/-- The index `2`. -/
def e₂ : Ix N := ⟨Arithmetic.add 𝟏 𝟏, (le_def _ _).2 one_le_two, Or.inr rfl⟩

theorem e₁_val : (e₁ : Ix N).val = 1 := rfl
theorem e₂_val : (e₂ : Ix N).val = 1 + 1 := rfl

theorem e₁_ne_e₂ : (e₁ : Ix N) ≠ e₂ := by
  intro h
  have h' := congrArg Elem.val h
  rw [e₁_val, e₂_val] at h'
  have : (1 : N.Z) < 1 + 1 := lt_add_of_pos_right _ zero_lt_one
  exact absurd h' (ne_of_lt this)

theorem e₂_ne_e₁ : (e₂ : Ix N) ≠ e₁ := fun h => e₁_ne_e₂ h.symm

theorem ix_cases (r : Ix N) : r = e₁ ∨ r = e₂ := by
  have h1 : (1 : N.Z) ≤ r.val := (le_def _ _).1 r.mem.1
  have h2 : r.val ≤ 1 + 1 := (le_def _ _).1 r.mem.2
  have h1' := (map_le_map_iff (intEquiv N.Z)).2 h1
  have h2' := (map_le_map_iff (intEquiv N.Z)).2 h2
  rw [map_one] at h1'
  rw [map_add, map_one] at h2'
  rcases (show intEquiv N.Z r.val = 1 ∨ intEquiv N.Z r.val = 2 by omega) with h | h
  · left
    apply TheoryLayer.Proofs.Fields.Elem.ext'
    exact (intEquiv N.Z).injective (show intEquiv N.Z r.val = intEquiv N.Z e₁.val by rw [h, e₁_val, map_one])
  · right
    apply TheoryLayer.Proofs.Fields.Elem.ext'
    exact (intEquiv N.Z).injective (show intEquiv N.Z r.val = intEquiv N.Z e₂.val by rw [h, e₂_val, map_add, map_one]; rfl)

theorem val_le_one_iff (r : Ix N) : (TheoryLayer.Numbers.Order.lt r.val 𝟏 ∨ r.val = 𝟏) ↔ r = e₁ := by
  rw [le_def]
  rcases ix_cases r with rfl | rfl
  · exact iff_of_true (le_of_eq rfl) rfl
  · exact iff_of_false (not_le.2 (lt_add_of_pos_right _ zero_lt_one)) e₂_ne_e₁

section Fin

variable [TheoryLayer.Sets.Finite (Ix N)]

/-- The finite type `{1, 2}`. -/
noncomputable instance fintypeIx : Fintype (Ix N) :=
  @Fintype.ofFinite _ (TheoryLayer.Proofs.LinearAlgebra.finite_of_finite (Ix N))

noncomputable instance decEqIx : DecidableEq (Ix N) := Classical.decEq _

theorem univ_eq : (Finset.univ : Finset (Ix N)) = {e₁, e₂} := by
  ext r
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact ix_cases r

theorem sum_ix {M : Type*} [AddCommMonoid M] (f : Ix N → M) : ∑ r, f r = f e₁ + f e₂ := by
  rw [univ_eq, Finset.sum_pair e₁_ne_e₂]

theorem mul_apply' (A B : Matrix (Ix N) (Ix N) ℂ) (r s : Ix N) :
    (A * B) r s = A r e₁ * B e₁ s + A r e₂ * B e₂ s := by
  rw [Matrix.mul_apply, sum_ix]

theorem matrix_ext {A B : Matrix (Ix N) (Ix N) ℂ} (h11 : A e₁ e₁ = B e₁ e₁) (h12 : A e₁ e₂ = B e₁ e₂)
    (h21 : A e₂ e₁ = B e₂ e₁) (h22 : A e₂ e₂ = B e₂ e₂) : A = B := by
  ext r s
  rcases ix_cases r with rfl | rfl <;> rcases ix_cases s with rfl | rfl <;> assumption

theorem signM_11 : signM N 𝟏 𝟏 e₁ e₁ = 1 := by
  rw [signM_apply, if_pos rfl]
  exact if_pos (Or.inr rfl)

theorem signM_22 : signM N 𝟏 𝟏 e₂ e₂ = -1 := by
  rw [signM_apply, if_pos rfl, if_neg]
  rw [val_le_one_iff]
  exact e₂_ne_e₁

theorem signM_12 : signM N 𝟏 𝟏 e₁ e₂ = 0 := by
  rw [signM_apply, if_neg e₁_ne_e₂]

theorem signM_21 : signM N 𝟏 𝟏 e₂ e₁ = 0 := by
  rw [signM_apply, if_neg e₂_ne_e₁]

/-- The entries of `g* J g`. -/
theorem starJ_apply (M : Matrix (Ix N) (Ix N) ℂ) (r s : Ix N) :
    (star M * signM N 𝟏 𝟏 * M) r s = star (M e₁ r) * M e₁ s - star (M e₂ r) * M e₂ s := by
  simp only [mul_apply', signM_11, signM_22, signM_12, signM_21, Matrix.star_apply]
  ring

/-- **The equations of `U(1,1)`**: `|u|² − |w|² = 1`, `ū v − w̄ d = 0`, `|v|² − |d|² = −1`. -/
structure Eqs (M : Matrix (Ix N) (Ix N) ℂ) : Prop where
  h11 : star (M e₁ e₁) * M e₁ e₁ - star (M e₂ e₁) * M e₂ e₁ = 1
  h12 : star (M e₁ e₁) * M e₁ e₂ - star (M e₂ e₁) * M e₂ e₂ = 0
  h22 : star (M e₁ e₂) * M e₁ e₂ - star (M e₂ e₂) * M e₂ e₂ = -1

theorem eqs_iff (M : Matrix (Ix N) (Ix N) ℂ) : star M * signM N 𝟏 𝟏 * M = signM N 𝟏 𝟏 ↔ Eqs M := by
  constructor
  · intro h
    have e11 := congrFun (congrFun h e₁) e₁
    have e12 := congrFun (congrFun h e₁) e₂
    have e22 := congrFun (congrFun h e₂) e₂
    rw [starJ_apply] at e11 e12 e22
    rw [signM_11] at e11
    rw [signM_12] at e12
    rw [signM_22] at e22
    exact ⟨e11, e12, e22⟩
  · intro h
    apply matrix_ext
    · rw [starJ_apply, signM_11]; exact h.h11
    · rw [starJ_apply, signM_12]; exact h.h12
    · rw [starJ_apply, signM_21]
      have := congrArg star h.h12
      simp only [star_sub, star_mul, star_star, star_zero] at this
      rw [← this]
    · rw [starJ_apply, signM_22]; exact h.h22

/-! ## Consequences of the equations -/

theorem star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]; rfl

namespace Eqs

variable {M : Matrix (Ix N) (Ix N) ℂ} (h : Eqs M)
include h

theorem normSq_u : Complex.normSq (M e₁ e₁) = 1 + Complex.normSq (M e₂ e₁) := by
  have := h.h11
  rw [star_mul_self, star_mul_self] at this
  have : (Complex.normSq (M e₁ e₁) : ℂ) = (1 + Complex.normSq (M e₂ e₁) : ℝ) := by
    push_cast; linear_combination this
  exact_mod_cast this

theorem normSq_d : Complex.normSq (M e₂ e₂) = 1 + Complex.normSq (M e₁ e₂) := by
  have := h.h22
  rw [star_mul_self, star_mul_self] at this
  have : (Complex.normSq (M e₂ e₂) : ℂ) = (1 + Complex.normSq (M e₁ e₂) : ℝ) := by
    push_cast; linear_combination -this
  exact_mod_cast this

theorem u_ne : M e₁ e₁ ≠ 0 := by
  intro h0
  have := h.normSq_u
  rw [h0, map_zero] at this
  linarith [Complex.normSq_nonneg (M e₂ e₁)]

theorem d_ne : M e₂ e₂ ≠ 0 := by
  intro h0
  have := h.normSq_d
  rw [h0, map_zero] at this
  linarith [Complex.normSq_nonneg (M e₁ e₂)]

/-- `ū (d u − w v) = d`. -/
theorem star_u_det : star (M e₁ e₁) * (M e₂ e₂ * M e₁ e₁ - M e₂ e₁ * M e₁ e₂) = M e₂ e₂ := by
  linear_combination (M e₂ e₂) * h.h11 - (M e₂ e₁) * h.h12

theorem det_ne : M e₂ e₂ * M e₁ e₁ - M e₂ e₁ * M e₁ e₂ ≠ 0 := by
  intro h0
  have := h.star_u_det
  rw [h0, mul_zero] at this
  exact h.d_ne this.symm

theorem normSq_pi_lt : Complex.normSq (M e₂ e₁ / M e₁ e₁) < 1 := by
  rw [Complex.normSq_div, div_lt_one (Complex.normSq_pos.2 h.u_ne), h.normSq_u]
  linarith

/-- An element `k` of `U(1,1)` with `k₂₁ = 0` is diagonal with entries of absolute value `1`. -/
theorem diag_of_21 (h21 : M e₂ e₁ = 0) :
    M e₁ e₂ = 0 ∧ star (M e₁ e₁) * M e₁ e₁ = 1 ∧ star (M e₂ e₂) * M e₂ e₂ = 1 := by
  have h11 := h.h11
  have h12 := h.h12
  rw [h21, star_zero, zero_mul, sub_zero] at h11 h12
  have h12' : M e₁ e₂ = 0 := by
    rcases mul_eq_zero.1 h12 with h0 | h0
    · exfalso; rw [h0, zero_mul] at h11; exact zero_ne_one h11
    · exact h0
  refine ⟨h12', h11, ?_⟩
  have := h.h22
  rw [h12', star_zero, zero_mul, zero_sub] at this
  linear_combination -this

end Eqs

/-- The entries of `g k` for a diagonal `k`. -/
theorem mul_diag_11 (M K : Matrix (Ix N) (Ix N) ℂ) (h21 : K e₂ e₁ = 0) : (M * K) e₁ e₁ = M e₁ e₁ * K e₁ e₁ := by
  rw [mul_apply', h21, mul_zero, add_zero]

theorem mul_diag_21 (M K : Matrix (Ix N) (Ix N) ℂ) (h21 : K e₂ e₁ = 0) : (M * K) e₂ e₁ = M e₂ e₁ * K e₁ e₁ := by
  rw [mul_apply', h21, mul_zero, add_zero]

theorem mul_diag_22 (M K : Matrix (Ix N) (Ix N) ℂ) (h12 : K e₁ e₂ = 0) : (M * K) e₂ e₂ = M e₂ e₂ * K e₂ e₂ := by
  rw [mul_apply', h12, mul_zero, zero_add]

/-- If `g' = g k` and `g`, `g'` have the same `w/u`, then `k₂₁ = 0`. -/
theorem k21_eq_zero {M K : Matrix (Ix N) (Ix N) ℂ} (h : Eqs M)
    (hpi : (M * K) e₂ e₁ * M e₁ e₁ = M e₂ e₁ * (M * K) e₁ e₁) : K e₂ e₁ = 0 := by
  rw [mul_apply', mul_apply'] at hpi
  have : K e₂ e₁ * (M e₂ e₂ * M e₁ e₁ - M e₂ e₁ * M e₁ e₂) = 0 := by linear_combination hpi
  rcases mul_eq_zero.1 this with h0 | h0
  · exact h0
  · exact absurd h0 h.det_ne

/-! ## The section `z ↦ s(z)` of `U(1,1) → disk` -/

/-- `s(z) = (1 − |z|²)^(−1/2) [[1, z̄], [z, 1]]`. -/
noncomputable def secM (z : ℂ) : Matrix (Ix N) (Ix N) ℂ :=
  fun r s => ((Real.sqrt (1 - Complex.normSq z))⁻¹ : ℝ) *
    (if r = e₁ then (if s = e₁ then 1 else star z) else (if s = e₁ then z else 1))

theorem secM_11 (z : ℂ) : (secM z : Matrix (Ix N) (Ix N) ℂ) e₁ e₁ = ((Real.sqrt (1 - Complex.normSq z))⁻¹ : ℝ) := by
  simp [secM]

theorem secM_21 (z : ℂ) : (secM z : Matrix (Ix N) (Ix N) ℂ) e₂ e₁ =
    ((Real.sqrt (1 - Complex.normSq z))⁻¹ : ℝ) * z := by
  simp [secM, e₂_ne_e₁]

theorem secM_12 (z : ℂ) : (secM z : Matrix (Ix N) (Ix N) ℂ) e₁ e₂ =
    ((Real.sqrt (1 - Complex.normSq z))⁻¹ : ℝ) * star z := by
  simp [secM, e₂_ne_e₁]

theorem secM_22 (z : ℂ) : (secM z : Matrix (Ix N) (Ix N) ℂ) e₂ e₂ = ((Real.sqrt (1 - Complex.normSq z))⁻¹ : ℝ) := by
  simp [secM, e₂_ne_e₁]

theorem eqs_secM {z : ℂ} (hz : Complex.normSq z < 1) : Eqs (secM z : Matrix (Ix N) (Ix N) ℂ) := by
  have hpos : 0 < 1 - Complex.normSq z := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (Real.sqrt (1 - Complex.normSq z))⁻¹ = c := ⟨_, rfl⟩
  have hc2 : c * c * (1 - Complex.normSq z) = 1 := by
    rw [← hc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hc2' : (c : ℂ) * c * (1 - (Complex.normSq z : ℂ)) = 1 := by exact_mod_cast hc2
  have hsc : star (c : ℂ) = c := Complex.conj_ofReal c
  have hzz : star z * z = (Complex.normSq z : ℂ) := star_mul_self z
  have hzz' : z * star z = (Complex.normSq z : ℂ) := by rw [mul_comm]; exact hzz
  refine ⟨?_, ?_, ?_⟩
  · rw [secM_11, secM_21, hc, star_mul', hsc]
    linear_combination hc2' - (c : ℂ) * c * hzz
  · rw [secM_11, secM_12, secM_21, secM_22, hc, star_mul', hsc]
    ring
  · rw [secM_12, secM_22, hc, star_mul', hsc, star_star]
    linear_combination -hc2' + (c : ℂ) * c * hzz'

theorem pi_secM {z : ℂ} (hz : Complex.normSq z < 1) :
    (secM z : Matrix (Ix N) (Ix N) ℂ) e₂ e₁ / (secM z : Matrix (Ix N) (Ix N) ℂ) e₁ e₁ = z := by
  rw [secM_21, secM_11]
  have : ((Real.sqrt (1 - Complex.normSq z))⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by linarith)).ne'
  rw [mul_comm, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 this), mul_one]

theorem normSq_secM_11 {z : ℂ} (hz : Complex.normSq z < 1) :
    Complex.normSq ((secM z : Matrix (Ix N) (Ix N) ℂ) e₁ e₁) = (1 - Complex.normSq z)⁻¹ := by
  rw [secM_11, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by linarith)]

/-! ## The Lie algebra elements `A₀`, `B₀` -/

/-- `A₀ = ½ (E₁₂ + E₂₁)`, as a matrix of Mathlib. -/
noncomputable def Am : Matrix (Ix N) (Ix N) ℂ := fun r s => if r = s then 0 else 1 / 2

/-- `B₀ = −(i/2) (E₁₂ − E₂₁)`, as a matrix of Mathlib. -/
noncomputable def Bm : Matrix (Ix N) (Ix N) ℂ :=
  fun r s => if r = s then 0 else if r = e₁ then -(Complex.I / 2) else Complex.I / 2

@[simp] theorem Am_11 : (Am : Matrix (Ix N) (Ix N) ℂ) e₁ e₁ = 0 := by simp [Am]
@[simp] theorem Am_12 : (Am : Matrix (Ix N) (Ix N) ℂ) e₁ e₂ = 1 / 2 := by simp [Am, e₁_ne_e₂]
@[simp] theorem Am_21 : (Am : Matrix (Ix N) (Ix N) ℂ) e₂ e₁ = 1 / 2 := by simp [Am, e₂_ne_e₁]
@[simp] theorem Am_22 : (Am : Matrix (Ix N) (Ix N) ℂ) e₂ e₂ = 0 := by simp [Am]
@[simp] theorem Bm_11 : (Bm : Matrix (Ix N) (Ix N) ℂ) e₁ e₁ = 0 := by simp [Bm]
@[simp] theorem Bm_12 : (Bm : Matrix (Ix N) (Ix N) ℂ) e₁ e₂ = -(Complex.I / 2) := by simp [Bm, e₁_ne_e₂]
@[simp] theorem Bm_21 : (Bm : Matrix (Ix N) (Ix N) ℂ) e₂ e₁ = Complex.I / 2 := by simp [Bm, e₂_ne_e₁]
@[simp] theorem Bm_22 : (Bm : Matrix (Ix N) (Ix N) ℂ) e₂ e₂ = 0 := by simp [Bm]

/-- The book's matrix `A₀`. -/
noncomputable def A₀ : Ix N → Ix N → N.C := ofMatrix N Am

/-- The book's matrix `B₀`. -/
noncomputable def B₀ : Ix N → Ix N → N.C := ofMatrix N Bm

theorem toMatrix_A₀ : toMatrix N (A₀ : Ix N → Ix N → N.C) = Am := toMatrix_ofMatrix N _
theorem toMatrix_B₀ : toMatrix N (B₀ : Ix N → Ix N → N.C) = Bm := toMatrix_ofMatrix N _

/-- `(G A₀)_{r1} + i (G B₀)_{r1} = 0`. -/
theorem mulAB_col1 (M : Matrix (Ix N) (Ix N) ℂ) (r : Ix N) :
    (M * (Am : Matrix (Ix N) (Ix N) ℂ)) r e₁ + Complex.I * (M * (Bm : Matrix (Ix N) (Ix N) ℂ)) r e₁ = 0 := by
  rw [mul_apply', mul_apply']
  simp only [Am_11, Am_21, Bm_11, Bm_21]
  linear_combination (M r e₂ / 2) * Complex.I_mul_I

/-- `conj (G A₀)₂₂ + i conj (G B₀)₂₂ = 0`. -/
theorem mulAB_22 (M : Matrix (Ix N) (Ix N) ℂ) :
    star ((M * (Am : Matrix (Ix N) (Ix N) ℂ)) e₂ e₂) + Complex.I * star ((M * (Bm : Matrix (Ix N) (Ix N) ℂ)) e₂ e₂) = 0 := by
  rw [mul_apply', mul_apply']
  simp only [Am_12, Am_22, Bm_12, Bm_22, mul_zero, add_zero]
  have hs : ∀ z : ℂ, star z = (starRingEnd ℂ) z := fun z => rfl
  simp only [hs, map_mul, map_div₀, map_neg, Complex.conj_I, map_one, map_ofNat]
  linear_combination ((starRingEnd ℂ) (M e₂ e₁) / 2) * Complex.I_mul_I

section Claims

variable [TheoryLayer.DiscreteSeries.Claims1]

theorem lie_A₀ : lieAlgebra (unitaryPQ N 𝟏 𝟏) (A₀ : Ix N → Ix N → N.C) := by
  rw [lieAlgebra_unitaryPQ_iff, toMatrix_A₀]
  apply matrix_ext <;>
  · simp only [Matrix.add_apply, mul_apply', Matrix.star_apply, signM_11, signM_12, signM_21, signM_22,
      Matrix.zero_apply, Am_11, Am_12, Am_21, Am_22]
    simp

theorem lie_B₀ : lieAlgebra (unitaryPQ N 𝟏 𝟏) (B₀ : Ix N → Ix N → N.C) := by
  rw [lieAlgebra_unitaryPQ_iff, toMatrix_B₀]
  apply matrix_ext <;>
  · simp only [Matrix.add_apply, mul_apply', Matrix.star_apply, signM_11, signM_12, signM_21, signM_22,
      Matrix.zero_apply, Bm_11, Bm_12, Bm_21, Bm_22]
    simp [Complex.conj_I]
    try ring

theorem toMatrix_elementary (r s : Ix N) (a b : Ix N) :
    toMatrix N (elementary r s) a b = if a = r ∧ b = s then 1 else 0 := by
  rw [toMatrix_apply]
  unfold elementary
  split_ifs <;> simp [TheoryLayer.Proofs.Fields.one_def, TheoryLayer.Proofs.Fields.zero_def]

/-- `E₁₂ = A₀ + i B₀`. -/
theorem elementary12_eq : (elementary e₁ e₂ : Ix N → Ix N → N.C) = add A₀ (smul (imag N) B₀) := by
  apply toMatrix_injective N
  rw [toMatrix_add, toMatrix_smul, complexHom_imag, toMatrix_A₀, toMatrix_B₀]
  apply matrix_ext <;>
  · simp only [toMatrix_elementary, Matrix.add_apply, Matrix.smul_apply, Am_11, Am_12, Am_21, Am_22, Bm_11, Bm_12,
      Bm_21, Bm_22, e₁_ne_e₂, e₂_ne_e₁]
    simp
    try ring_nf
    try simp [Complex.I_sq]
    try ring

/-- `E₂₁ = A₀ + i (−B₀)`. -/
theorem elementary21_eq : (elementary e₂ e₁ : Ix N → Ix N → N.C) = add A₀ (smul (imag N) (neg B₀)) := by
  apply toMatrix_injective N
  rw [toMatrix_add, toMatrix_smul, toMatrix_neg, complexHom_imag, toMatrix_A₀, toMatrix_B₀]
  apply matrix_ext <;>
  · simp only [toMatrix_elementary, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Am_11, Am_12, Am_21,
      Am_22, Bm_11, Bm_12, Bm_21, Bm_22, e₁_ne_e₂, e₂_ne_e₁]
    simp
    try ring_nf
    try simp [Complex.I_sq]
    try ring

end Claims

end Fin

end TheoryLayer.Proofs.Examples.U11
