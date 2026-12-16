import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Isotypic

/-!
# The equations of the book give the vanishing of the projected derivative tensors

Untrusted proof code. Let `A`, `B` be irreducible representations of `U(p)`, `U(q)` with highest weights `a`, `b`, and
let `f : U(p,q) → A ⊗ B` be a smooth function satisfying the equations of the book `DiscreteSeries`
(`SatisfiesEquations`). The derivative tensors `H₊ f(g)`, `H₋ f(g)` are determined by `f` and `g`
(`isHPlus_unique`, `isHMinus_unique`), and:

* **B3 (plus)**, `box_HPlus_eq_zero`: if `x_i < y_j` and `H = H₊ f(g)`, then
  `box (plusProj (gen A) (wtZ a) i) (minusProj (gen B) (wtZ b) j) H = 0`;
* **B3 (minus)**, `box_HMinus_eq_zero`: if `y_j < x_i` and `H = H₋ f(g)`, then
  `box (minusProj (gen A) (wtZ a) i) (plusProj (gen B) (wtZ b) j) H = 0`.

Here `H` is read over Mathlib's complex numbers, `box` is the operator of `Box.lean` and the projectors are those of
`Projectors.lean` for the generators `gen A i k = dA(E_ik)`, `gen B j l = dB(E_jl)` and the integer weights `wtZ a`,
`wtZ b`. The statements hold for all rows `i`, `j`: for a row which may not receive (or lose) a box the projector is
`0`. They follow from B2 (`box_plus_eq_zero`, `box_minus_eq_zero` of `Isotypic.lean`), whose assumption is the inner
statement of the equations.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.Representations (IsIrreducible zero)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ raise lower rowX rowY plusAction minusAction kron IsHPlus IsHMinus
  SatisfiesEquations)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsSmooth complexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Pieri
open Matrix

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : TheoryLayer.FunctionsOnGroups.IsClosedSet (unitaryPQ N p q))
  (hR : IsRealForm (unitaryPQ N p q)) {f : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hf : IsSmooth hG f)
  (g : Elem (unitaryPQ N p q))

omit [TheoryLayer.DiscreteSeries.Claims1] [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))]
  [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] in
/-- The index set `{1, …, n}` is empty unless `n > 0`. -/
theorem pos_of_index {n : N.Z} (i : Index N n) : 0 < n :=
  lt_of_lt_of_le zero_lt_one (le_trans (mem_index i).1 (mem_index i).2)

omit [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] [TheoryLayer.Sets.Finite JA]
  [TheoryLayer.Sets.Finite JB] in
/-- **The derivative tensor `H₊ f(g)` is determined by `f` and `g`.** -/
theorem isHPlus_unique {H H' : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C}
    (h : IsHPlus hG hc hR f hf g H) (h' : IsHPlus hG hc hR f hf g H') : H = H' := by
  funext x
  obtain ⟨⟨α, i⟩, ⟨β, j⟩⟩ := x
  have hp : 0 < p := pos_of_index i
  have hq : 0 < q := pos_of_index j
  exact (h i j (ι₂ hp j) (ι₁ hq i) α β rfl rfl).trans (h' i j (ι₂ hp j) (ι₁ hq i) α β rfl rfl).symm

omit [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] [TheoryLayer.Sets.Finite JA]
  [TheoryLayer.Sets.Finite JB] in
/-- **The derivative tensor `H₋ f(g)` is determined by `f` and `g`.** -/
theorem isHMinus_unique {H H' : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C}
    (h : IsHMinus hG hc hR f hf g H) (h' : IsHMinus hG hc hR f hf g H') : H = H' := by
  funext x
  obtain ⟨⟨α, i⟩, ⟨β, j⟩⟩ := x
  have hp : 0 < p := pos_of_index i
  have hq : 0 < q := pos_of_index j
  exact (h i j (ι₁ hq i) (ι₂ hp j) α β rfl rfl).trans (h' i j (ι₁ hq i) (ι₂ hp j) α β rfl rfl).symm

variable {A : Un N p → JA → JA → N.C} {B : Un N q → JB → JB → N.C} (hA : IsRepresentationOfUn A)
  (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A) (hBi : IsIrreducible N B) {a : Weight N p} {b : Weight N q}
  (hAw : HasHighestWeight A hA a) (hBw : HasHighestWeight B hB b)
  (hsat : SatisfiesEquations hG hc hR a b A B f hf)

include hAi hBi hAw hBw hsat in
/-- **B3 (plus).** For a smooth `f` satisfying the equations and rows `i`, `j` with `x_i < y_j`: the component of
`H₊ f(g)` in the eigenspaces of the rows `i` of `A ⊗ V_p` and `j` of `B ⊗ V_q*` vanishes. -/
theorem box_HPlus_eq_zero (i : Index N p) (j : Index N q) (hxy : rowX a i < rowY b j)
    {H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C} (hH : IsHPlus hG hc hR f hf g H) :
    box (plusProj (gen A) (wtZ a) i) (minusProj (gen B) (wtZ b) j) (fun x => complexHom N (H x)) = 0 :=
  box_plus_eq_zero A B hA hB hAi hBi hAw hBw i j H fun JC JD _ _ C D hC hD hCi hCw hDi hDw φ hφ => by
    obtain ⟨H', hH', h0⟩ := (hsat g).1 i j hxy JC JD C D hC hD hCi hCw hDi hDw φ hφ
    rwa [isHPlus_unique hG hc hR hf g hH' hH] at h0

include hAi hBi hAw hBw hsat in
/-- **B3 (minus).** For a smooth `f` satisfying the equations and rows `i`, `j` with `y_j < x_i`: the component of
`H₋ f(g)` in the eigenspaces of the rows `i` of `A ⊗ V_p*` and `j` of `B ⊗ V_q` vanishes. -/
theorem box_HMinus_eq_zero (i : Index N p) (j : Index N q) (hyx : rowY b j < rowX a i)
    {H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C} (hH : IsHMinus hG hc hR f hf g H) :
    box (minusProj (gen A) (wtZ a) i) (plusProj (gen B) (wtZ b) j) (fun x => complexHom N (H x)) = 0 :=
  box_minus_eq_zero A B hA hB hAi hBi hAw hBw i j H fun JC JD _ _ C D hC hD hCi hCw hDi hDw φ hφ => by
    obtain ⟨H', hH', h0⟩ := (hsat g).2 i j hyx JC JD C D hC hD hCi hCw hDi hDw φ hφ
    rwa [isHMinus_unique hG hc hR hf g hH' hH] at h0

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
