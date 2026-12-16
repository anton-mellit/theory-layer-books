import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Crossing

/-!
# The divided difference of a product of linear factors in the Lagrange basis

Untrusted proof code. Mathlib and the divided difference `divDiff` of `Crossing.lean` only.

Let `S` be a finite set, `ν_s` (`s ∈ S`) pairwise different complex numbers and `c = Π_{s ∈ S} (X − ν_s)`. The divided
difference `q = divDiff c z` is the polynomial with `(z − X) q = c(z) − c` (`divDiff_unique`: it is the only one).

* `eval_divDiff_node`: `q(ν_s) = Π_{s' ∈ S, s' ≠ s} (z − ν_s')`. Indeed with `c = (X − ν_s) c_s`, the polynomial
  `c_s(z) + (X − ν_s) divDiff c_s z` satisfies the equation of `q`.
* `degree_divDiff_lt`: `deg q < |S|`.
* **Step 3**, `divDiff_prod_eq_sum_basis`: `q = Σ_{s ∈ S} (Π_{s' ≠ s} (z − ν_s')) L_s`, where `L_s` is the Lagrange
  basis polynomial (`Lagrange.basis S ν s`): both sides have degree `< |S|` and the same values at the nodes.
* `aeval_divDiff_subtype`: the same after evaluation at an element `x` of an algebra, with `S` the set of the
  elements with a property `P` of a finite type, and the sum indexed by a type `I` with a bijection onto `S`:
  `q(x) = Σ_{i : I} (Π_{i' ≠ i} (z − ν_{e i'})) L_{e i}(x)`.
* `bilin_sum_smul`: `f(Σ_i c_i u_i, Σ_j d_j v_j) = Σ_{i,j} c_i d_j f(u_i, v_j)` for a bilinear map `f`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open Polynomial Finset
open TheoryLayer.Proofs.DiscreteSeries.Crossing (divDiff divDiff_spec)

/-- The divided difference is the only solution `q` of `(z − X) q = c(z) − c`. -/
theorem divDiff_unique {c q : ℂ[X]} {z : ℂ} (h : (C z - X) * q = C (c.eval z) - c) : q = divDiff c z := by
  have hne : (C z - X : ℂ[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r : ℂ[X] => r.coeff 1) h0
    simp at h1
  exact mul_left_cancel₀ hne (h.trans (divDiff_spec c z).symm)

variable {ι : Type*} [DecidableEq ι] (S : Finset ι) (ν : ι → ℂ) (z : ℂ)

/-- The value of the divided difference of `Π_{k ∈ S} (X − ν_k)` at the node `ν_s`: `Π_{k ≠ s} (z − ν_k)`. -/
theorem eval_divDiff_node {s : ι} (hs : s ∈ S) :
    (divDiff (∏ k ∈ S, (X - C (ν k))) z).eval (ν s) = ∏ k ∈ S.erase s, (z - ν k) := by
  have hc : ∏ k ∈ S, (X - C (ν k)) = (X - C (ν s)) * ∏ k ∈ S.erase s, (X - C (ν k)) :=
    (Finset.mul_prod_erase S _ hs).symm
  have h1 : (C z - X) * (C ((∏ k ∈ S.erase s, (X - C (ν k))).eval z) +
      (X - C (ν s)) * divDiff (∏ k ∈ S.erase s, (X - C (ν k))) z) =
      C ((∏ k ∈ S, (X - C (ν k))).eval z) - ∏ k ∈ S, (X - C (ν k)) := by
    rw [hc, eval_mul, eval_sub, eval_X, eval_C, C_mul, C_sub]
    linear_combination (X - C (ν s)) * divDiff_spec (∏ k ∈ S.erase s, (X - C (ν k))) z
  rw [← divDiff_unique h1, eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_prod]
  simp only [eval_sub, eval_X, eval_C]

omit [DecidableEq ι] in
/-- The divided difference of `Π_{k ∈ S} (X − ν_k)` has degree less than `|S|`. -/
theorem degree_divDiff_lt : (divDiff (∏ k ∈ S, (X - C (ν k))) z).degree < S.card := by
  unfold divDiff
  set r : ℂ[X] := ∏ k ∈ S, (X - C (ν k)) - C ((∏ k ∈ S, (X - C (ν k))).eval z) with hr
  by_cases h0 : r = 0
  · rw [h0, zero_divByMonic, degree_zero]
    exact WithBot.bot_lt_coe _
  · refine lt_of_lt_of_le (degree_divByMonic_lt r (X - C z) h0 ?_) ?_
    · rw [degree_X_sub_C]
      exact zero_lt_one
    · refine (degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine degree_le_of_natDegree_le ?_
        rw [natDegree_finsetProd_X_sub_C_eq_card]
      · exact degree_C_le.trans (by exact_mod_cast Nat.zero_le _)

variable {S ν}

/-- **Step 3, the Lagrange expansion of the divided difference**: for pairwise different `ν_s`,
`divDiff (Π_{s ∈ S} (X − ν_s)) z = Σ_{s ∈ S} (Π_{s' ≠ s} (z − ν_s')) L_s`. -/
theorem divDiff_prod_eq_sum_basis (hν : Set.InjOn ν S) :
    divDiff (∏ k ∈ S, (X - C (ν k))) z = ∑ s ∈ S, (∏ k ∈ S.erase s, (z - ν k)) • Lagrange.basis S ν s := by
  rw [Lagrange.eq_interpolate_of_eval_eq (r := fun s => ∏ k ∈ S.erase s, (z - ν k)) hν (degree_divDiff_lt S ν z)
    fun s hs => eval_divDiff_node S ν z hs, Lagrange.interpolate_apply]
  exact Finset.sum_congr rfl fun s _ => (smul_eq_C_mul _).symm

/-- A product over the elements with the property `P` other than `s`, as a product over the subtype. -/
theorem prod_filter_erase {n : Type*} [Fintype n] [DecidableEq n] (P : n → Prop) [DecidablePred P]
    [DecidableEq {k // P k}] (g : n → ℂ) (s : {k // P k}) :
    ∏ k ∈ (univ.filter P).erase s.1, g k = ∏ k ∈ univ.erase s, g k.1 := by
  have h : (univ.filter P).erase s.1 = (univ.erase s).map (Function.Embedding.subtype P) := by
    ext x
    simp only [mem_erase, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.subtype_apply, and_true]
    constructor
    · rintro ⟨hne, hP⟩
      exact ⟨⟨x, hP⟩, fun e => hne (congrArg Subtype.val e), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun e => hy (Subtype.ext e), y.2⟩
  rw [h, Finset.prod_map]
  rfl

/-- **The Lagrange expansion of the divided difference, evaluated in an algebra and indexed by a type `I` in
bijection with the nodes**: `q(x) = Σ_{i : I} (Π_{i' ≠ i} (z − ν_{e i'})) L_{e i}(x)`. -/
theorem aeval_divDiff_subtype {R : Type*} [Ring R] [Algebra ℂ R] (x : R) {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → Prop) [DecidablePred P] {ν : n → ℂ} (hν : Set.InjOn ν (univ.filter P : Finset n)) {I : Type*}
    [Fintype I] [DecidableEq I] (e : I ≃ {k // P k}) (z : ℂ) :
    aeval x (divDiff (∏ k ∈ univ.filter P, (X - C (ν k))) z) =
      ∑ i : I, (∏ i' ∈ univ.erase i, (z - ν (e i').1)) • aeval x (Lagrange.basis (univ.filter P) ν (e i).1) := by
  classical
  rw [divDiff_prod_eq_sum_basis z hν, map_sum, Finset.sum_subtype (p := P) (univ.filter P) (fun x => by simp),
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, prod_filter_erase P (fun k => z - ν k) (e i)]
  congr 1
  exact (Finset.prod_equiv e (by simp) (fun _ _ => rfl)).symm

/-- A bilinear map on two linear combinations. -/
theorem bilin_sum_smul {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] (f : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) {I J : Type*} [Fintype I] [Fintype J] (c : I → ℂ)
    (d : J → ℂ) (u : I → M₁) (v : J → M₂) :
    f (∑ i, c i • u i) (∑ j, d j • v j) = ∑ i, ∑ j, (c i * d j) • f (u i) (v j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
