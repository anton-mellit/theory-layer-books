import Mathlib

/-!
# Exponentials of matrices (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.HighestWeight.Unique`.

* **Every unitary matrix is the exponential of a skew-Hermitian matrix** (`exists_skew_exp_eq`). With the continuous
  functional calculus of the C⋆-algebra of matrices (L2 operator norm): for a unitary `g`, `X = cfc (z ↦ i arg z) g`
  is skew-Hermitian and `exp X = g`, since `exp (i arg z) = z` on the unit circle, which contains the (finite)
  spectrum of `g`.
* **Invariant subspaces of `D` are invariant under `exp D`** (`exp_mem_of_mem`), for a pair of matrices acting on a
  product: `exp D v` is the sum of the series `Dⁿ v / n!`, and a subspace is closed.
-/

namespace TheoryLayer.Proofs.HighestWeight

open Complex
open scoped Matrix

theorem exists_skew_exp_eq {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℂ) (hg : star g * g = 1) :
    ∃ X : Matrix ι ι ℂ, star X = -X ∧ NormedSpace.exp X = g := by
  open scoped Matrix.Norms.L2Operator in
  have hu : g ∈ unitary (Matrix ι ι ℂ) := ⟨hg, mul_eq_one_comm.1 hg⟩
  have hn : IsStarNormal g := ⟨by rw [Commute, SemiconjBy, hu.1, hu.2]⟩
  let h : ℂ → ℂ := fun z => I * (arg z : ℂ)
  have hc : ContinuousOn h (spectrum ℂ g) := (Matrix.finite_spectrum g).continuousOn _
  refine ⟨cfc h g, ?_, ?_⟩
  · rw [← cfc_star, ← cfc_neg]
    congr 1
    funext z
    simp [h]
  · rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← Complex.exp_eq_exp_ℂ, ← cfc_comp' (hf := hc) (hg := Complex.continuous_exp.continuousOn)]
    conv_rhs => rw [← cfc_id' ℂ g]
    refine cfc_congr fun y hy => ?_
    have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary hu hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy₁
    have : I * y.arg = log y :=
      Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
    simp only [h, this]
    rw [exp_log hy0]

open scoped Matrix.Norms.Operator in
theorem hasSum_exp_mulVec {J : Type} [Fintype J] [DecidableEq J] (D : Matrix J J ℂ) (u : J → ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (D ^ n *ᵥ u)) (NormedSpace.exp D *ᵥ u) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) D
  let φ : Matrix J J ℂ →+ (J → ℂ) :=
    { toFun := fun M => M *ᵥ u, map_zero' := Matrix.zero_mulVec u, map_add' := fun M M' => Matrix.add_mulVec M M' u }
  have hφ : Continuous φ := Continuous.matrix_mulVec continuous_id continuous_const
  have := h.map φ hφ
  simp only [φ, Function.comp_def, Matrix.smul_mulVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  convert this using 2
  rfl

/-- **A subspace invariant under `(D, D')` is invariant under `(exp D, exp D')`.** -/
theorem exp_mem_of_mem {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    (D : Matrix J J ℂ) (D' : Matrix J' J' ℂ) (W : Submodule ℂ ((J → ℂ) × (J' → ℂ)))
    (hW : ∀ p ∈ W, (D *ᵥ p.1, D' *ᵥ p.2) ∈ W) (p : (J → ℂ) × (J' → ℂ)) (hp : p ∈ W) :
    (NormedSpace.exp D *ᵥ p.1, NormedSpace.exp D' *ᵥ p.2) ∈ W := by
  have hpow : ∀ n : ℕ, (D ^ n *ᵥ p.1, D' ^ n *ᵥ p.2) ∈ W := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have := hW _ ih
      simpa [pow_succ', ← Matrix.mulVec_mulVec] using this
  have hs := (hasSum_exp_mulVec D p.1).prodMk (hasSum_exp_mulVec D' p.2)
  have hc : IsClosed (W : Set ((J → ℂ) × (J' → ℂ))) := W.closed_of_finiteDimensional
  refine hc.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun n => ?_)
  refine W.sum_mem fun i _ => ?_
  simpa using W.smul_mem ((i.factorial : ℂ)⁻¹) (hpow i)

end TheoryLayer.Proofs.HighestWeight
