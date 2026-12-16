import Mathlib
import TheoryLayer.Drafts.ArchimedeanDiscreteSeries
import TheoryLayer.Proofs.FunctionsOnGroups.Linear
import TheoryLayer.Proofs.DiscreteSeries.Solutions
import TheoryLayer.Proofs.FunctionsOnPowers.Smooth
import TheoryLayer.Proofs.FunctionsOnPowers.Square

/-!
# Slices and the linear structure of the solutions on `U(p,q)^V`

Untrusted proof code, a helper of `TheoryLayer.Proofs.ArchimedeanDiscreteSeries`.

* **Covariance and the equations on `U(p,q)` are linear and invariant under left translation**, separately from
  smoothness and square integrability (`isCovariant_add`, `satisfiesEquations_add`, …). These are the parts of
  `isSolution_add`, `isSolution_smul`, `isSolution_lmul` and `isSolution_zero` of `DiscreteSeries/Solutions.lean`
  which do not involve square integrability: the slices of a solution on the power need not be square integrable.
* **Slices.** `slice f g v y` is the slice of `f : U(p,q)^V → ⊗_v (A_v ⊗ B_v)` at `(g, v, y)`:
  `h ↦ (x ↦ f(g')_{x'})`, with `g'` the family `g` with the entry at `v` replaced by `h` and `x'` the family `y` with
  the entry at `v` replaced by `x`. It is a slice in the sense of the book (`isSlice_slice`), and the only one
  (`eq_slice`), so `IsArchimedeanSolution` is a condition on the functions `slice f g v y`
  (`isArchimedeanSolution_iff`). Slices of sums, multiples and left translates are sums, multiples and left
  translates of slices.
* **The solutions on `U(p,q)^V` form a vector space invariant under left translation** (`isArchimedeanSolution_zero`,
  `_add`, `_smul`, `_lmulP`).
-/

noncomputable section

namespace TheoryLayer.Proofs.ArchimedeanDiscreteSeries

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LinearAlgebra (product apply)
open TheoryLayer.HighestWeight (Index Weight Un)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsClosedSet IsSmooth)
open TheoryLayer.FunctionsOnPowers (Power replace IsSmoothOnPower IsSquareIntegrableOnPower)
open TheoryLayer.DiscreteSeries (unitaryPQ IsCovariant SatisfiesEquations IsHPlus IsHMinus)
open TheoryLayer.ArchimedeanDiscreteSeries (Fibre IsSlice IsArchimedeanSolution)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.FunctionsOnGroups.Linear (lmul product_assoc isSmooth_add isSmooth_smul isSmooth_lmul
  isSmooth_zero crd_zero crd_add crd_smul crd_lmul)
open TheoryLayer.Proofs.DiscreteSeries.Solutions (apply_add' apply_smul' apply_zero')
open TheoryLayer.Proofs.FunctionsOnPowers (replace_self replace_of_ne eq_replace lmulP lmulP_replace sliceP
  isSmooth_sliceP isSmoothOnPower_zero isSmoothOnPower_add isSmoothOnPower_smul isSmoothOnPower_lmulP
  isSquareIntegrableOnPower_zero isSquareIntegrableOnPower_add isSquareIntegrableOnPower_smul
  isSquareIntegrableOnPower_lmulP)

set_option linter.unusedSectionVars false

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite_ads {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite_ads {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

/-! ## Covariance and the equations on `U(p,q)` -/

section Linear

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  (a : Weight N p) (b : Weight N q) {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

theorem isCovariant_zero :
    IsCovariant A B (fun _ _ => (0 : N.C) : Elem (unitaryPQ N p q) → Pair JA JB → N.C) := by
  intro g gk k kp kq _ _ _
  exact apply_zero' _

theorem isCovariant_add {f f' : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (h : IsCovariant A B f)
    (h' : IsCovariant A B f') : IsCovariant A B (fun g x => f g x + f' g x) := by
  intro g gk k kp kq hgk hkp hkq
  rw [apply_add', h g gk k kp kq hgk hkp hkq, h' g gk k kp kq hgk hkp hkq]

theorem isCovariant_smul (c : N.C) {f : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (h : IsCovariant A B f) :
    IsCovariant A B (fun g x => c * f g x) := by
  intro g gk k kp kq hgk hkp hkq
  rw [apply_smul', h g gk k kp kq hgk hkp hkq]

theorem isCovariant_lmul (k : Elem (unitaryPQ N p q)) {f : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (h : IsCovariant A B f) : IsCovariant A B (fun g => f (lmul hG k g)) := by
  intro g gk m mp mq hgk hmp hmq
  refine h (lmul hG k g) (lmul hG k gk) m mp mq ?_ hmp hmq
  show product k.val gk.val = product (product k.val g.val) m.val
  rw [hgk, product_assoc]

theorem satisfiesEquations_zero
    (hf : IsSmooth hG (fun _ _ => (0 : N.C) : Elem (unitaryPQ N p q) → Pair JA JB → N.C)) :
    SatisfiesEquations hG hc hR a b A B (fun _ _ => (0 : N.C)) hf := by
  intro g
  constructor
  · intro i j _ JC JD _ _ C D hC hD _ _ _ _ φ _
    refine ⟨fun _ => 0, fun i' j' r s α β _ _ => ?_, apply_zero' φ⟩
    rw [crd_zero hG hc hR]
  · intro i j _ JC JD _ _ C D hC hD _ _ _ _ φ _
    refine ⟨fun _ => 0, fun i' j' r s α β _ _ => ?_, apply_zero' φ⟩
    rw [crd_zero hG hc hR]

theorem satisfiesEquations_add {f f' : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hf : IsSmooth hG f)
    (hf' : IsSmooth hG f') (hf'' : IsSmooth hG (fun g x => f g x + f' g x))
    (heq : SatisfiesEquations hG hc hR a b A B f hf) (heq' : SatisfiesEquations hG hc hR a b A B f' hf') :
    SatisfiesEquations hG hc hR a b A B (fun g x => f g x + f' g x) hf'' := by
  intro g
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

theorem satisfiesEquations_smul (c : N.C) {f : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hf : IsSmooth hG f)
    (hf' : IsSmooth hG (fun g x => c * f g x)) (heq : SatisfiesEquations hG hc hR a b A B f hf) :
    SatisfiesEquations hG hc hR a b A B (fun g x => c * f g x) hf' := by
  intro g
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

theorem satisfiesEquations_lmul (k : Elem (unitaryPQ N p q)) {f : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hf : IsSmooth hG f) (hf' : IsSmooth hG (fun g => f (lmul hG k g)))
    (heq : SatisfiesEquations hG hc hR a b A B f hf) :
    SatisfiesEquations hG hc hR a b A B (fun g => f (lmul hG k g)) hf' := by
  intro g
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

end Linear

/-! ## Slices -/

section Slices

variable [TheoryLayer.DiscreteSeries.Claims1] [TheoryLayer.FunctionsOnPowers.Claims] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] {V : Type} {JA JB : V → Type}

open Classical in
/-- **The slice of `f` at `(g, v, y)`**: `h ↦ (x ↦ f(g')_{x'})`, where `g'` is `g` with the entry at `v` replaced by
`h`, and `x'` is `y` with the entry at `v` replaced by `x`. -/
def slice (f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C) (g : Power V (unitaryPQ N p q)) (v : V)
    (y : Fibre JA JB) : Elem (unitaryPQ N p q) → Pair (JA v) (JB v) → N.C :=
  fun h x => f (replace g v h) (Function.update y v x)

/-- A family of coordinates which agrees with `y` outside `v` and is `x` at `v` is `y` with the entry at `v` replaced
by `x`. -/
theorem eq_update [DecidableEq V] {y y' : Fibre JA JB} {v : V} {x : Pair (JA v) (JB v)} (h1 : y' v = x)
    (h2 : ∀ w, ¬ w = v → y' w = y w) : y' = Function.update y v x := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self, h1]
  · rw [Function.update_of_ne hw, h2 w hw]

/-- The slice is a slice in the sense of the book. -/
theorem isSlice_slice (f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C) (g : Power V (unitaryPQ N p q)) (v : V)
    (y : Fibre JA JB) : IsSlice f g v y (slice f g v y) := by
  classical
  intro h g' x x' h1 h2 h3 h4
  show f (replace g v h) (Function.update y v x) = f g' x'
  rw [eq_replace h1 h2, eq_update h3 h4]

/-- **A slice in the sense of the book is `slice f g v y`.** -/
theorem eq_slice {f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C} {g : Power V (unitaryPQ N p q)} {v : V}
    {y : Fibre JA JB} {s : Elem (unitaryPQ N p q) → Pair (JA v) (JB v) → N.C} (hs : IsSlice f g v y s) :
    s = slice f g v y := by
  classical
  funext h x
  exact hs h (replace g v h) x (Function.update y v x) (replace_self _ _ _) (fun w hw => replace_of_ne _ _ hw)
    (Function.update_self _ _ _) (fun w hw => Function.update_of_ne hw _ _)

theorem slice_eq_sliceP (f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C) (g : Power V (unitaryPQ N p q))
    (v : V) (y : Fibre JA JB) :
    slice f g v y = sliceP f g v (fun x => by classical exact Function.update y v x) := rfl

theorem slice_add (f f' : Power V (unitaryPQ N p q) → Fibre JA JB → N.C) (g : Power V (unitaryPQ N p q)) (v : V)
    (y : Fibre JA JB) :
    slice (fun g x => f g x + f' g x) g v y = fun h x => slice f g v y h x + slice f' g v y h x := rfl

theorem slice_smul (c : N.C) (f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C) (g : Power V (unitaryPQ N p q))
    (v : V) (y : Fibre JA JB) :
    slice (fun g x => c * f g x) g v y = fun h x => c * slice f g v y h x := rfl

theorem slice_zero (g : Power V (unitaryPQ N p q)) (v : V) (y : Fibre JA JB) :
    slice (fun _ _ => (0 : N.C)) g v y = fun _ _ => 0 := rfl

theorem slice_lmulP (hG : IsMatrixGroup (unitaryPQ N p q)) (k : Power V (unitaryPQ N p q))
    (f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C) (g : Power V (unitaryPQ N p q)) (v : V)
    (y : Fibre JA JB) :
    slice (fun g => f (lmulP hG k g)) g v y = fun h => slice f (lmulP hG k g) v y (lmul hG (k v) h) := by
  funext h x
  show f (lmulP hG k (replace g v h)) _ = f (replace (lmulP hG k g) v (lmul hG (k v) h)) _
  rw [lmulP_replace]

end Slices

/-! ## Solutions on the power -/

section Solutions

variable [TheoryLayer.DiscreteSeries.Claims1] [TheoryLayer.FunctionsOnPowers.Claims] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)]
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] {V : Type} [TheoryLayer.Sets.Finite V]
  {JA JB : V → Type} [∀ v, TheoryLayer.Sets.Finite (JA v)] [∀ v, TheoryLayer.Sets.Finite (JB v)]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  (a : V → Weight N p) (b : V → Weight N q) (A : (v : V) → Un N p → JA v → JA v → N.C)
  (B : (v : V) → Un N q → JB v → JB v → N.C)

/-- **Solutions, with the slices `slice f g v y`.** -/
theorem isArchimedeanSolution_iff (f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C) :
    IsArchimedeanSolution hG hc hR a b A B f ↔ IsSmoothOnPower hG f ∧ IsSquareIntegrableOnPower f ∧
      ∀ v g y, IsCovariant (A v) (B v) (slice f g v y) ∧
        ∃ hs : IsSmooth hG (slice f g v y),
          SatisfiesEquations hG hc hR (a v) (b v) (A v) (B v) (slice f g v y) hs := by
  constructor
  · rintro ⟨⟨hs, hsl⟩, hsq⟩
    exact ⟨hs, hsq, fun v g y => hsl v g y _ (isSlice_slice f g v y)⟩
  · rintro ⟨hs, hsq, hsl⟩
    refine ⟨⟨hs, fun v g y s hs' => ?_⟩, hsq⟩
    rw [eq_slice hs']
    exact hsl v g y

include hc in
/-- **The slices of a smooth function on the power are smooth** (`isSmooth_sliceP`). -/
theorem isSmooth_slice {f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C} (hf : IsSmoothOnPower hG f)
    (g : Power V (unitaryPQ N p q)) (v : V) (y : Fibre JA JB) : IsSmooth hG (slice f g v y) := by
  rw [slice_eq_sliceP]
  exact isSmooth_sliceP hG hc hf g v _

theorem isArchimedeanSolution_zero :
    IsArchimedeanSolution hG hc hR a b A B (fun _ _ => (0 : N.C)) := by
  refine (isArchimedeanSolution_iff hG hc hR a b A B _).2
    ⟨isSmoothOnPower_zero hG hc, isSquareIntegrableOnPower_zero hG hc, fun v g y => ?_⟩
  rw [slice_zero]
  exact ⟨isCovariant_zero (A v) (B v), isSmooth_zero hG hc,
    satisfiesEquations_zero hG hc hR (a v) (b v) (A v) (B v) _⟩

theorem isArchimedeanSolution_add {f f' : Power V (unitaryPQ N p q) → Fibre JA JB → N.C}
    (h : IsArchimedeanSolution hG hc hR a b A B f) (h' : IsArchimedeanSolution hG hc hR a b A B f') :
    IsArchimedeanSolution hG hc hR a b A B (fun g x => f g x + f' g x) := by
  rw [isArchimedeanSolution_iff] at h h' ⊢
  obtain ⟨hs, hsq, hsl⟩ := h
  obtain ⟨hs', hsq', hsl'⟩ := h'
  refine ⟨isSmoothOnPower_add hG hc hs hs', isSquareIntegrableOnPower_add hG hc hsq hsq', fun v g y => ?_⟩
  obtain ⟨hcov, hsm, heq⟩ := hsl v g y
  obtain ⟨hcov', hsm', heq'⟩ := hsl' v g y
  rw [slice_add]
  exact ⟨isCovariant_add (A v) (B v) hcov hcov', isSmooth_add hG hc hsm hsm',
    satisfiesEquations_add hG hc hR (a v) (b v) (A v) (B v) hsm hsm' _ heq heq'⟩

theorem isArchimedeanSolution_smul (c : N.C) {f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C}
    (h : IsArchimedeanSolution hG hc hR a b A B f) :
    IsArchimedeanSolution hG hc hR a b A B (fun g x => c * f g x) := by
  rw [isArchimedeanSolution_iff] at h ⊢
  obtain ⟨hs, hsq, hsl⟩ := h
  refine ⟨isSmoothOnPower_smul hG hc c hs, isSquareIntegrableOnPower_smul hG hc c hsq, fun v g y => ?_⟩
  obtain ⟨hcov, hsm, heq⟩ := hsl v g y
  rw [slice_smul]
  exact ⟨isCovariant_smul (A v) (B v) c hcov, isSmooth_smul hG hc c hsm,
    satisfiesEquations_smul hG hc hR (a v) (b v) (A v) (B v) c hsm _ heq⟩

theorem isArchimedeanSolution_lmulP (k : Power V (unitaryPQ N p q))
    {f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C} (h : IsArchimedeanSolution hG hc hR a b A B f) :
    IsArchimedeanSolution hG hc hR a b A B (fun g => f (lmulP hG k g)) := by
  rw [isArchimedeanSolution_iff] at h ⊢
  obtain ⟨hs, hsq, hsl⟩ := h
  refine ⟨isSmoothOnPower_lmulP hG hc k hs, isSquareIntegrableOnPower_lmulP hG hc k hsq, fun v g y => ?_⟩
  obtain ⟨hcov, hsm, heq⟩ := hsl v (lmulP hG k g) y
  rw [slice_lmulP]
  exact ⟨isCovariant_lmul hG (A v) (B v) (k v) hcov, isSmooth_lmul hG hc (k v) hsm,
    satisfiesEquations_lmul hG hc hR (a v) (b v) (A v) (B v) (k v) hsm _ heq⟩

end Solutions

end TheoryLayer.Proofs.ArchimedeanDiscreteSeries
