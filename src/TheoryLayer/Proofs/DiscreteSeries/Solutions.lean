import Mathlib
import TheoryLayer.Drafts.DiscreteSeries
import TheoryLayer.Proofs.FunctionsOnGroups.Linear

/-!
# The solutions form a representation

Untrusted proof code for the claims `SolutionsSubspace` and `SolutionsLeftInvariant` of the book
`TheoryLayer.Drafts.DiscreteSeries`. The general facts are in `FunctionsOnGroups/Linear.lean`: smoothness, square
integrability and the complexified right derivative behave linearly and commute with left translation. Here:

* covariance is linear (the book's `apply` is linear, `apply_add'`, `apply_smul'`) and is preserved by left
  translation (`(h g) k = h (g k)`);
* the equations are preserved: for a sum, `H₊ (f + f') = H₊ f + H₊ f'` entrywise and `φ` is linear; for a multiple,
  `H₊ (c f) = c H₊ f`; for a left translate, `H₊ (f ∘ L_h)(g) = H₊ f(h g)`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Solutions

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LinearAlgebra (product apply)
open TheoryLayer.HighestWeight (Index Weight Un)
open TheoryLayer.DiscreteSeries (unitaryPQ IsSolution IsCovariant SatisfiesEquations IsHPlus IsHMinus)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsClosedSet)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.FunctionsOnGroups.Linear

set_option linter.unusedSectionVars false

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

/-! ## The book's `apply` is linear -/

section Apply

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {I J : Type} [TheoryLayer.Sets.Finite I]
  [TheoryLayer.Sets.Finite J]

theorem apply_add' (M : I → J → N.C) (v w : J → N.C) :
    apply M (fun x => v x + w x) = fun i => apply M v i + apply M w i := by
  funext i
  rw [apply_eq, apply_eq, apply_eq]
  simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem apply_smul' (M : I → J → N.C) (c : N.C) (v : J → N.C) :
    apply M (fun x => c * v x) = fun i => c * apply M v i := by
  funext i
  rw [apply_eq, apply_eq]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem apply_zero' (M : I → J → N.C) : apply M (fun _ => (0 : N.C)) = fun _ => 0 := by
  funext i
  rw [apply_eq]
  simp [Matrix.mulVec, dotProduct]

end Apply

/-! ## Solutions -/

section Solutions

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  (a : Weight N p) (b : Weight N q) {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

theorem isSolution_zero :
    IsSolution hG hc hR a b A B (fun _ => TheoryLayer.Representations.zero N : Elem (unitaryPQ N p q) → _) := by
  have e : (fun _ => TheoryLayer.Representations.zero N : Elem (unitaryPQ N p q) → Pair JA JB → N.C) =
      fun _ _ => (0 : N.C) := rfl
  rw [e]
  refine ⟨isSmooth_zero hG hc, isSquareIntegrable_zero hG hc, ?_, ?_⟩
  · intro g gk k kp kq _ _ _
    exact apply_zero' _
  · intro g
    constructor
    · intro i j _ JC JD _ _ C D hC hD _ _ _ _ φ _
      refine ⟨fun _ => 0, fun i' j' r s α β _ _ => ?_, apply_zero' φ⟩
      rw [crd_zero hG hc hR]
    · intro i j _ JC JD _ _ C D hC hD _ _ _ _ φ _
      refine ⟨fun _ => 0, fun i' j' r s α β _ _ => ?_, apply_zero' φ⟩
      rw [crd_zero hG hc hR]

theorem isSolution_add {f f' f'' : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hff : f'' = fun g x => f g x + f' g x) (h : IsSolution hG hc hR a b A B f)
    (h' : IsSolution hG hc hR a b A B f') : IsSolution hG hc hR a b A B f'' := by
  subst hff
  obtain ⟨hf, hsq, hcov, heq⟩ := h
  obtain ⟨hf', hsq', hcov', heq'⟩ := h'
  refine ⟨isSmooth_add hG hc hf hf', isSquareIntegrable_add hG hc hsq hsq', ?_, ?_⟩
  · intro g gk k kp kq hgk hkp hkq
    rw [apply_add', hcov g gk k kp kq hgk hkp hkq, hcov' g gk k kp kq hgk hkp hkq]
  · intro g
    obtain ⟨hp, hm⟩ := heq g
    obtain ⟨hp', hm'⟩ := heq' g
    constructor
    · intro i j hij JC JD _ _ C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H, hH, hH0⟩ := hp i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H', hH', hH0'⟩ := hp' i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      refine ⟨fun x => H x + H' x, fun i' j' r s α β hr hs => ?_, ?_⟩
      · rw [crd_add hG hc hR hf hf']
        beta_reduce
        rw [hH i' j' r s α β hr hs, hH' i' j' r s α β hr hs]
      · rw [apply_add', hH0, hH0']
        funext x
        exact add_zero (0 : N.C)
    · intro i j hij JC JD _ _ C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H, hH, hH0⟩ := hm i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H', hH', hH0'⟩ := hm' i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      refine ⟨fun x => H x + H' x, fun i' j' r s α β hr hs => ?_, ?_⟩
      · rw [crd_add hG hc hR hf hf']
        beta_reduce
        rw [hH i' j' r s α β hr hs, hH' i' j' r s α β hr hs]
      · rw [apply_add', hH0, hH0']
        funext x
        exact add_zero (0 : N.C)

theorem isSolution_smul (c : N.C) {f f' : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hff : f' = fun g x => c * f g x) (h : IsSolution hG hc hR a b A B f) : IsSolution hG hc hR a b A B f' := by
  subst hff
  obtain ⟨hf, hsq, hcov, heq⟩ := h
  refine ⟨isSmooth_smul hG hc c hf, isSquareIntegrable_smul hG hc c hsq, ?_, ?_⟩
  · intro g gk k kp kq hgk hkp hkq
    rw [apply_smul', hcov g gk k kp kq hgk hkp hkq]
  · intro g
    obtain ⟨hp, hm⟩ := heq g
    constructor
    · intro i j hij JC JD _ _ C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H, hH, hH0⟩ := hp i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      refine ⟨fun x => c * H x, fun i' j' r s α β hr hs => ?_, ?_⟩
      · rw [crd_smul hG hc hR c hf]
        beta_reduce
        rw [hH i' j' r s α β hr hs]
      · rw [apply_smul', hH0]
        funext x
        exact mul_zero c
    · intro i j hij JC JD _ _ C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H, hH, hH0⟩ := hm i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      refine ⟨fun x => c * H x, fun i' j' r s α β hr hs => ?_, ?_⟩
      · rw [crd_smul hG hc hR c hf]
        beta_reduce
        rw [hH i' j' r s α β hr hs]
      · rw [apply_smul', hH0]
        funext x
        exact mul_zero c

theorem isSolution_lmul (k : Elem (unitaryPQ N p q)) {f f' : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hff : f' = fun g => f (lmul hG k g)) (h : IsSolution hG hc hR a b A B f) :
    IsSolution hG hc hR a b A B f' := by
  subst hff
  obtain ⟨hf, hsq, hcov, heq⟩ := h
  refine ⟨isSmooth_lmul hG hc k hf, isSquareIntegrable_lmul hG hc k hsq, ?_, ?_⟩
  · intro g gk m mp mq hgk hmp hmq
    refine hcov (lmul hG k g) (lmul hG k gk) m mp mq ?_ hmp hmq
    show product k.val gk.val = product (product k.val g.val) m.val
    rw [hgk, product_assoc]
  · intro g
    obtain ⟨hp, hm⟩ := heq (lmul hG k g)
    constructor
    · intro i j hij JC JD _ _ C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H, hH, hH0⟩ := hp i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      refine ⟨H, fun i' j' r s α β hr hs => ?_, hH0⟩
      rw [crd_lmul hG hc hR k hf]
      exact hH i' j' r s α β hr hs
    · intro i j hij JC JD _ _ C D hC hD h1 h2 h3 h4 φ hφ
      obtain ⟨H, hH, hH0⟩ := hm i j hij JC JD C D hC hD h1 h2 h3 h4 φ hφ
      refine ⟨H, fun i' j' r s α β hr hs => ?_, hH0⟩
      rw [crd_lmul hG hc hR k hf]
      exact hH i' j' r s α β hr hs

end Solutions

end TheoryLayer.Proofs.DiscreteSeries.Solutions

namespace TheoryLayer.Proofs.DiscreteSeries

open TheoryLayer.Proofs.DiscreteSeries.Solutions

/-- **The solutions form a vector space.** -/
theorem solutionsSubspace [TheoryLayer.DiscreteSeries.Claims1] : TheoryLayer.DiscreteSeries.SolutionsSubspace := by
  intro N p q _ _ _ hG hc hR a b JA JB _ _ A B
  refine ⟨isSolution_zero hG hc hR a b A B, fun f f' f'' hff h h' => ?_, fun c f f' hff h => ?_⟩
  · exact isSolution_add hG hc hR a b A B (funext fun g => funext fun x => hff g x) h h'
  · exact isSolution_smul hG hc hR a b A B c (funext fun g => funext fun x => hff g x) h

/-- **Left translates of solutions are solutions.** -/
theorem solutionsLeftInvariant [TheoryLayer.DiscreteSeries.Claims1] :
    TheoryLayer.DiscreteSeries.SolutionsLeftInvariant := by
  intro N p q _ _ _ hG hc hR a b JA JB _ _ A B h f f' hff hf
  exact isSolution_lmul hG hc hR a b A B h (funext fun g => hff g _ rfl) hf

end TheoryLayer.Proofs.DiscreteSeries
