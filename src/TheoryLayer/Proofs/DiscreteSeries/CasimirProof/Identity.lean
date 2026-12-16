import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.SecondOrder
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Interpolation

/-!
# The crossing identity for covariant functions, in the Pieri projectors

Untrusted proof code. Notation of `SecondOrder.lean`; `A`, `B` are irreducible with highest weights `a`, `b`,
`𝔸 = (dA(E_ik))`, `𝔹 = (dB(E_jl))`, `l_k = a_k − k` and `m_k = b_k − k` are the shifted weights (`ell`), and `p`, `q`
are the numbers of rows. `c⁻_a = Π_{i : IsMinus} (X − (l_i + p))` and `c⁺_a = Π_{k : IsPlus} (X − (l_k + 1))` are the
reduced characteristic polynomials of `𝔸` and `𝔸ᵀ` (`cMinus`, `cPlus`), and `minusProj_i`, `plusProj_k` are the
Lagrange basis polynomials of their roots at `𝔸`, `𝔸ᵀ`.

* **The projectors in the divided differences** (`aeval_divDiff_cMinus`, `aeval_transpose_divDiff_cPlus`): by the
  Lagrange expansion, `(divDiff c⁻_a z)(𝔸) = Σ_{i : IsMinus} Π_{i' ≠ i} (z − (l_i' + p)) minusProj_i` and
  `(divDiff c⁺_a z)(𝔸ᵀ) = Σ_{k : IsPlus} Π_{k' ≠ k} (z − (l_k' + 1)) plusProj_k`; the sums may be indexed through a
  bijection.
* **Steps 2 and 3** (`crossing_identity`). Put `X' = (divDiff c⁻_a z)(𝔸)`, `Y' = (divDiff c⁺_b t)(𝔹ᵀ)`. By the reduced
  crossing identity (`gen_reduced_crossing`), `X'ᵀ = (divDiff c⁺_a (z − p))(𝔸ᵀ)` and
  `Y'ᵀ = (divDiff c⁻_b (t + q))(𝔹)`. Step 1 gives `Nminus X' Y' F = Nplus X'ᵀ Y'ᵀ F + ζ F̂` with a scalar `ζ` which
  depends only on `A`, `B`, `z`, `t`. Expanding the four matrices in the projectors: for all complex `z`, `t`,
  `Σ_{i,j} Π_{i' ≠ i} (z − (l_i' + p)) Π_{j' ≠ j} (t − (m_j' + 1)) Nminus (minusProj_i) (plusProj_j) F`
  `= Σ_{k,l} Π_{k' ≠ k} (z − (l_k' + 1 + p)) Π_{l' ≠ l} (t − m_l') Nplus (plusProj_k) (minusProj_l) F + ζ F̂`,
  with `i`, `l` running over the rows with `IsMinus` and `j`, `k` over the rows with `IsPlus`. In the statement the
  right side is indexed by `i`, `j` through given bijections `eA : i ↦ k` and `eB : j ↦ l`.
* **Step 4** (`Nminus_proj_eq_zero`, `Nplus_proj_eq_zero`). If `F` satisfies the equations of the book:
  `Nminus (minusProj_i) (plusProj_j) F = 0` for `y_j < x_i`, and `Nplus (plusProj_k) (minusProj_l) F = 0` for
  `x_k < y_l` (the vanishing theorems `box_HMinus_eq_zero`, `box_HPlus_eq_zero`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn HasHighestWeight)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ IsCovariant rowX rowY SatisfiesEquations)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsSmooth)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.PieriBridge
open TheoryLayer.Proofs.DiscreteSeries.Pieri (IsPlus IsMinus ell cPlus cMinus ell_injective)
open TheoryLayer.Proofs.DiscreteSeries.Crossing (divDiff)
open Matrix Polynomial Finset

set_option linter.unusedSectionVars false

/-! ## The projectors in the divided differences -/

section Expansion

/- In this section the equality of a linearly ordered index set is decided as in the folder `Pieri`. -/
attribute [local instance 200] LinearOrder.toDecidableEq

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [AddCommGroup M] [Module ℂ M]
  (E : n → n → Module.End ℂ M) {a : n → ℤ} (ha : ∀ i j : n, i ≤ j → a j ≤ a i) {I : Type} [Fintype I]
  [DecidableEq I]

include ha in
/-- `(divDiff c⁻ z)(𝔸) = Σ_i Π_{i' ≠ i} (z − (l_i' + p)) minusProj_i`, the sum over the rows which may lose a box,
indexed through a bijection `e`. -/
theorem aeval_divDiff_cMinus (e : I ≃ {i // IsMinus a i}) (z : ℂ) :
    aeval (of E) (divDiff (cMinus a) z) =
      ∑ i : I, (∏ i' ∈ univ.erase i, (z - ((ell a (e i').1 : ℂ) + Fintype.card n))) • minusProj E a (e i).1 :=
  aeval_divDiff_subtype (of E) (IsMinus a) (ν := fun k => (ell a k : ℂ) + Fintype.card n)
    (fun i _ j _ hij => ell_injective ha (by simpa using hij)) e z

include ha in
/-- `(divDiff c⁺ z)(𝔸ᵀ) = Σ_k Π_{k' ≠ k} (z − (l_k' + 1)) plusProj_k`, the sum over the rows which may receive a
box, indexed through a bijection `e`. -/
theorem aeval_transpose_divDiff_cPlus (e : I ≃ {k // IsPlus a k}) (z : ℂ) :
    aeval (of E)ᵀ (divDiff (cPlus a) z) =
      ∑ i : I, (∏ i' ∈ univ.erase i, (z - ((ell a (e i').1 : ℂ) + 1))) • plusProj E a (e i).1 :=
  aeval_divDiff_subtype (of E)ᵀ (IsPlus a) (ν := fun k => (ell a k : ℂ) + 1)
    (fun i _ j _ hij => ell_injective ha (by simpa using hij)) e z

end Expansion

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q))
  (hR : IsRealForm (unitaryPQ N p q)) {A : Un N p → JA → JA → N.C} {B : Un N q → JB → JB → N.C}
  (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A) {a : Weight N p}
  (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B) {b : Weight N q} (hBw : HasHighestWeight B hB b)

/-! ## Steps 2 and 3 -/

include hc hR hAi hAw hBi hBw in
/-- **Steps 2 and 3: the crossing identity for covariant functions, in the projectors.** For all complex `z`, `t`
there is a complex number `ζ`, depending only on `A`, `B`, `z`, `t`, such that for every smooth covariant `F`
`Σ_{i,j} Π_{i' ≠ i} (z − (l_i' + p)) Π_{j' ≠ j} (t − (m_j' + 1)) Nminus (minusProj_i) (plusProj_j) F`
`= Σ_{i,j} Π_{i' ≠ i} (z − (l_{eA i'} + 1 + p)) Π_{j' ≠ j} (t − m_{eB j'}) Nplus (plusProj_{eA i}) (minusProj_{eB j}) F`
`+ ζ F̂`, where `i` runs over the rows of `a` which may lose a box, `j` over the rows of `b` which may receive a box,
and `eA`, `eB` are bijections onto the rows of `a` which may receive a box and the rows of `b` which may lose one. -/
theorem crossing_identity (eA : {i // IsMinus (wtZ a) i} ≃ {k // IsPlus (wtZ a) k})
    (eB : {j // IsPlus (wtZ b) j} ≃ {l // IsMinus (wtZ b) l}) (z t : ℂ) :
    ∃ ζ : ℂ, ∀ F : Elem (unitaryPQ N p q) → Pair JA JB → N.C, IsCovariant A B F → IsSmooth hG F →
      ∑ i : {i // IsMinus (wtZ a) i}, ∑ j : {j // IsPlus (wtZ b) j},
        ((∏ i' ∈ univ.erase i, (z - ((ell (wtZ a) i'.1 : ℂ) + Fintype.card (Index N p)))) *
          ∏ j' ∈ univ.erase j, (t - ((ell (wtZ b) j'.1 : ℂ) + 1))) •
          Nminus hp hq hG F (minusProj (gen A) (wtZ a) i.1) (plusProj (gen B) (wtZ b) j.1) =
      ∑ i : {i // IsMinus (wtZ a) i}, ∑ j : {j // IsPlus (wtZ b) j},
        ((∏ i' ∈ univ.erase i, (z - ((ell (wtZ a) (eA i').1 : ℂ) + 1 + Fintype.card (Index N p)))) *
          ∏ j' ∈ univ.erase j, (t - (ell (wtZ b) (eB j').1 : ℂ))) •
          Nplus hp hq hG F (plusProj (gen A) (wtZ a) (eA i).1) (minusProj (gen B) (wtZ b) (eB j).1) +
        ζ • hat F := by
  have haA : ∀ i j : Index N p, i ≤ j → wtZ a j ≤ wtZ a i := fun i j hij => gen_antitone hA hAi hAw hij
  have haB : ∀ i j : Index N q, i ≤ j → wtZ b j ≤ wtZ b i := fun i j hij => gen_antitone hB hBi hBw hij
  have hX : aeval (of (gen A)) (divDiff (cMinus (wtZ a)) z) = ∑ i : {i // IsMinus (wtZ a) i},
      (∏ i' ∈ univ.erase i, (z - ((ell (wtZ a) i'.1 : ℂ) + Fintype.card (Index N p)))) •
        minusProj (gen A) (wtZ a) i.1 := aeval_divDiff_cMinus (gen A) haA (Equiv.refl _) z
  have hY : aeval (of (gen B))ᵀ (divDiff (cPlus (wtZ b)) t) = ∑ j : {j // IsPlus (wtZ b) j},
      (∏ j' ∈ univ.erase j, (t - ((ell (wtZ b) j'.1 : ℂ) + 1))) • plusProj (gen B) (wtZ b) j.1 :=
    aeval_transpose_divDiff_cPlus (gen B) haB (Equiv.refl _) t
  have hXt : (aeval (of (gen A)) (divDiff (cMinus (wtZ a)) z))ᵀ = ∑ i : {i // IsMinus (wtZ a) i},
      (∏ i' ∈ univ.erase i, (z - ((ell (wtZ a) (eA i').1 : ℂ) + 1 + Fintype.card (Index N p)))) •
        plusProj (gen A) (wtZ a) (eA i).1 := by
    rw [gen_reduced_crossing hA hAi hAw z, aeval_transpose_divDiff_cPlus (gen A) haA eA]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by ring
  have hYt : (aeval (of (gen B))ᵀ (divDiff (cPlus (wtZ b)) t))ᵀ = ∑ j : {j // IsPlus (wtZ b) j},
      (∏ j' ∈ univ.erase j, (t - (ell (wtZ b) (eB j').1 : ℂ))) • minusProj (gen B) (wtZ b) (eB j).1 := by
    have h := gen_reduced_crossing hB hBi hBw (t + Fintype.card (Index N q))
    rw [add_sub_cancel_right] at h
    rw [← h, Matrix.transpose_transpose, aeval_divDiff_cMinus (gen B) haB eB]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by ring
  obtain ⟨ζ, hζ⟩ := Zop_scalar hA hB hAi hAw hBi hBw (divDiff (cMinus (wtZ a)) z) (divDiff (cPlus (wtZ b)) t)
  refine ⟨ζ, fun F hcov hF => ?_⟩
  funext g
  have h1 := Nminus_eq_Nplus_transpose hp hq hG (aeval (of (gen A)) (divDiff (cMinus (wtZ a)) z))
    (aeval (of (gen B))ᵀ (divDiff (cPlus (wtZ b)) t)) hc hR hA hB hcov hF g
  rw [hζ, Matrix.smul_mulVec, Matrix.one_mulVec, hXt, hYt, hX, hY, bilin_sum_smul, bilin_sum_smul] at h1
  rw [h1]
  rfl

/-! ## Step 4 -/

variable {F : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hF : IsSmooth hG F)
  (hsat : SatisfiesEquations hG hc hR a b A B F hF)

include hAi hAw hBi hBw hsat in
/-- **Step 4 (minus).** For a smooth `F` satisfying the equations and rows with `y_j < x_i`:
`Nminus (minusProj_i) (plusProj_j) F = 0`. -/
theorem Nminus_proj_eq_zero (i : Index N p) (j : Index N q) (hyx : rowY b j < rowX a i) :
    Nminus hp hq hG F (minusProj (gen A) (wtZ a) i) (plusProj (gen B) (wtZ b) j) = 0 :=
  Nminus_eq_zero_of_box hp hq hG _ _ hc hR hF fun g _ hH =>
    box_HMinus_eq_zero hG hc hR hF g hA hB hAi hBi hAw hBw hsat i j hyx hH

include hAi hAw hBi hBw hsat in
/-- **Step 4 (plus).** For a smooth `F` satisfying the equations and rows with `x_k < y_l`:
`Nplus (plusProj_k) (minusProj_l) F = 0`. -/
theorem Nplus_proj_eq_zero (k : Index N p) (l : Index N q) (hxy : rowX a k < rowY b l) :
    Nplus hp hq hG F (plusProj (gen A) (wtZ a) k) (minusProj (gen B) (wtZ b) l) = 0 :=
  Nplus_eq_zero_of_box hp hq hG _ _ hc hR hF fun g _ hH =>
    box_HPlus_eq_zero hG hc hR hF g hA hB hAi hBi hAw hBw hsat k l hxy hH

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
