import Mathlib
import TheoryLayer.Drafts.ArchimedeanDiscreteSeries
import TheoryLayer.Proofs.FunctionsOnGroups.Linear
import TheoryLayer.Proofs.FunctionsOnPowers.Group
import TheoryLayer.Proofs.FunctionsOnPowers.Smooth
import TheoryLayer.Proofs.FunctionsOnPowers.Square
import TheoryLayer.Proofs.ArchimedeanDiscreteSeries.Slices

/-!
# Proof of the claim `ExistsAtInfinityForLargeGap` of the book `TheoryLayer.Drafts.ArchimedeanDiscreteSeries`

Untrusted proof code. At every place `v` the claim `ExistsForLargeGap` of the book `DiscreteSeries` gives a non-zero
solution `f_v : U(p,q) → A_v ⊗ B_v`. Their product

  `f(g)_x = ∏_v f_v(g_v)_{x_v}` (`prodFun`)

is a non-zero solution on `U(p,q)^V`:

* **Slices.** The slice of `f` at `(g, v, y)` is `c · f_v`, with `c = ∏_{w ≠ v} f_w(g_w)_{y_w}` (`slice_prodFun`); so
  it is covariant, smooth and satisfies the equations, by linearity (`isCovariant_smul`, `satisfiesEquations_smul`).
* **Smooth on the power.** The partial right derivative of `f` in the direction `(v, X)` is the product with `f_v`
  replaced by its right derivative `R_X f_v` (`isPartialRightDerivative_prodFun`: the other factors are constant along
  the curve); `R_X f_v` is smooth (`isSmooth_of_isRightDerivative`), so by induction every product of smooth
  functions is of class `Cᵏ` on the power for every `k` (`clsP_prodFun`).
* **Square integrable on the power.** `|f(g)_x|² = ∏_v |f_v(g_v)_{x_v}|²`; each factor is integrable for the Haar
  measure of `U(p,q)` (`integrable_normSq_of_isSquareIntegrable`), so the product is integrable for the product of the
  Haar measures (`Integrable.fintype_prod`), which is the Haar measure `haarP` of the power.
* **Non-zero.** Choose at every place `g_v`, `x_v` with `f_v(g_v)_{x_v} ≠ 0`; the product is not `0`
  (`prodFun_ne_zero`). If `V` is empty the product is the constant `1` and all of this still holds.
-/

noncomputable section

namespace TheoryLayer.Proofs.ArchimedeanDiscreteSeries

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LieAlgebra (lieAlgebra)
open TheoryLayer.HighestWeight (Index Weight Un)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsClosedSet IsSmooth IsRightDerivative
  IsSquareIntegrable)
open TheoryLayer.FunctionsOnPowers (Power replace IsPartialRightDerivative IsContinuousOnPower
  IsSquareIntegrableOnPower)
open TheoryLayer.DiscreteSeries (unitaryPQ)
open TheoryLayer.ArchimedeanDiscreteSeries (Fibre)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp IsClosedMatrix haarG isContinuousFunction_iff)
open TheoryLayer.Proofs.FunctionsOnGroups.Linear (isSmooth_iff isSmooth_smul)
open TheoryLayer.Proofs.FunctionsOnPowers (PGrp haarP replace_self replace_of_ne isPartialRightDerivative_iff clsP
  isSmoothOnPower_iff isContinuousOnPower_iff isSquareIntegrableOnPower_of_integrable
  integrable_normSq_of_isSquareIntegrable)
open scoped TheoryLayer.Proofs.FunctionsOnGroups
open MeasureTheory

set_option linter.unusedSectionVars false

attribute [local instance] TheoryLayer.Proofs.FunctionsOnPowers.finiteOfFinite
  TheoryLayer.Proofs.FunctionsOnPowers.fintypeOfFinite

/-! ## Products of functions on the factors -/

section Product

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I]
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) {V : Type} [Fintype V] {K : V → Type}

/-- **The product of functions on the factors**: `(∏ F)(g)_x = ∏_v F_v(g_v)_{x_v}`. -/
def prodFun (F : (v : V) → Elem G → K v → N.C) : Power V G → ((v : V) → K v) → N.C :=
  fun g x => ∏ v, F v (g v) (x v)

variable [DecidableEq V]

theorem prodFun_replace (F : (v : V) → Elem G → K v → N.C) (g : Power V G) (v : V) (k : Elem G)
    (x : (v : V) → K v) :
    prodFun F (replace g v k) x = (∏ w ∈ Finset.univ.erase v, F w (g w) (x w)) * F v k (x v) := by
  unfold prodFun
  rw [← Finset.prod_erase_mul Finset.univ (fun w => F w (replace g v k w) (x w)) (Finset.mem_univ v),
    replace_self]
  congr 1
  exact Finset.prod_congr rfl fun w hw => by rw [replace_of_ne _ _ (Finset.ne_of_mem_erase hw)]

theorem prodFun_update (F : (v : V) → Elem G → K v → N.C) (v : V) (d : Elem G → K v → N.C) (g : Power V G)
    (x : (v : V) → K v) :
    prodFun (Function.update F v d) g x = (∏ w ∈ Finset.univ.erase v, F w (g w) (x w)) * d (g v) (x v) := by
  unfold prodFun
  rw [← Finset.prod_erase_mul Finset.univ (fun w => Function.update F v d w (g w) (x w)) (Finset.mem_univ v),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

/-- **The partial right derivative of a product** in the direction `(v, X)`: the product with the factor at `v`
replaced by its right derivative. -/
theorem isPartialRightDerivative_prodFun [∀ v, Fintype (K v)] (F : (v : V) → Elem G → K v → N.C) {v : V}
    {X : I → I → N.C} {hX : lieAlgebra G X} {d : Elem G → K v → N.C} (hd : IsRightDerivative hG (F v) X hX d) :
    IsPartialRightDerivative hG (prodFun F) v X hX (prodFun (Function.update F v d)) := by
  rw [isPartialRightDerivative_iff]
  intro g x
  simp only [prodFun_replace, prodFun_update, map_mul]
  exact (TheoryLayer.Proofs.FunctionsOnGroups.IsRightDerivative.hasDerivAt hG hd (g v) (x v)).const_mul _

/-- **The right derivative of a smooth function is smooth.** -/
theorem isSmooth_of_isRightDerivative {J : Type} {f d : Elem G → J → N.C} {X : I → I → N.C}
    {hX : lieAlgebra G X} (hf : IsSmooth hG f) (hd : IsRightDerivative hG f X hX d) : IsSmooth hG d := by
  rw [isSmooth_iff] at hf ⊢
  intro m
  obtain ⟨d', hd', hm⟩ := hf (m + 1) X hX
  rw [TheoryLayer.Proofs.FunctionsOnGroups.IsRightDerivative.unique hG hd hd']
  exact hm

/-- **A product of smooth functions on the factors is of class `Cᵏ` on the power**, for every `k`. -/
theorem clsP_prodFun [∀ v, Fintype (K v)] (hc : IsClosedMatrix G) :
    ∀ (m : ℕ) (F : (v : V) → Elem G → K v → N.C), (∀ v, IsSmooth hG (F v)) → clsP hG m (prodFun F)
  | 0, F, hF => (isContinuousOnPower_iff hG hc V _).2 fun x => by
      simp only [prodFun, map_prod]
      exact continuous_finsetProd _ fun v _ =>
        ((isContinuousFunction_iff hG hc (F v)).1 ((isSmooth_iff hG _).1 (hF v) 0) (x v)).comp
          (continuous_apply v)
  | m + 1, F, hF => fun v X hX => by
      obtain ⟨d, hd, -⟩ := (isSmooth_iff hG _).1 (hF v) 1 X hX
      refine ⟨_, isPartialRightDerivative_prodFun hG F hd, clsP_prodFun hc m _ fun w => ?_⟩
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self]
        exact isSmooth_of_isRightDerivative hG (hF w) hd
      · rw [Function.update_of_ne hw]
        exact hF w

/-- **A product of non-zero functions is not zero.** -/
theorem prodFun_ne_zero {F : (v : V) → Elem G → K v → N.C} (hF : ∀ v, ¬ F v = fun _ _ => 0) :
    ¬ prodFun F = fun _ _ => 0 := by
  intro h
  have hex : ∀ v, ∃ g x, ¬ F v g x = 0 := fun v => by
    by_contra hv
    push Not at hv
    exact hF v (funext fun g => funext fun x => hv g x)
  choose g x hgx using hex
  have h1 := congrArg (complexHom N) (congrFun (congrFun h g) x)
  simp only [prodFun, map_prod, map_zero] at h1
  obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.1 h1
  exact hgx v ((map_eq_zero_iff (complexHom N) (complexHom_injective N)).1 hv)

end Product

/-! ## Square integrability of products -/

section Square

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I]
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) (hc : IsClosedMatrix G) {V : Type}
  [TheoryLayer.Sets.Finite V] {K : V → Type}

include hG hc in
/-- **A product of square-integrable functions on the factors is square integrable on the power**: `|f_x|²` is the
product of the `|f_v|²`, integrable for the product `haarP` of the Haar measures. -/
theorem isSquareIntegrableOnPower_prodFun (F : (v : V) → Elem G → K v → N.C) (hF : ∀ v, IsSquareIntegrable (F v))
    (hcont : IsContinuousOnPower N (prodFun F)) : IsSquareIntegrableOnPower (prodFun F) := by
  refine isSquareIntegrableOnPower_of_integrable hG hc hcont fun x => ?_
  have e : (fun g : PGrp hG hc V => Complex.normSq (complexHom N (prodFun F g x))) =
      fun g => ∏ i, Complex.normSq (complexHom N (F i (g i) (x i))) := by
    funext g
    simp only [prodFun, map_prod]
  rw [e]
  exact Integrable.fintype_prod (f := fun i (h : Grp hG hc) => Complex.normSq (complexHom N (F i h (x i))))
    (μ := fun _ => haarG hG hc) fun i => integrable_normSq_of_isSquareIntegrable hG hc (hF i) (x i)

end Square

/-! ## The slices of a product -/

section Slices

variable [TheoryLayer.DiscreteSeries.Claims1] [TheoryLayer.FunctionsOnPowers.Claims] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] {V : Type} [Fintype V] {JA JB : V → Type}

open Classical in
/-- **The slice of a product at `(g, v, y)`** is `c · f_v`, with `c = ∏_{w ≠ v} f_w(g_w)_{y_w}`. -/
theorem slice_prodFun (F : (v : V) → Elem (unitaryPQ N p q) → Pair (JA v) (JB v) → N.C)
    (g : Power V (unitaryPQ N p q)) (v : V) (y : Fibre JA JB) :
    slice (prodFun F) g v y = fun h x => (∏ w ∈ Finset.univ.erase v, F w (g w) (y w)) * F v h x := by
  funext h x
  unfold slice
  rw [prodFun_replace, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

end Slices

/-! ## Existence -/

/-- **Existence for the large gap at every place**, from existence at each place (the claim `ExistsForLargeGap` of
the book `DiscreteSeries`). -/
theorem existsAtInfinityForLargeGap [TheoryLayer.DiscreteSeries.Claims] [TheoryLayer.FunctionsOnPowers.Claims] :
    TheoryLayer.ArchimedeanDiscreteSeries.ExistsAtInfinityForLargeGap := by
  classical
  intro N p q _ _ _ V _ hp hq a b hab hgap JA JB _ _ A B hA hB hAi hBi hG hc hR
  have hex := fun v => TheoryLayer.DiscreteSeries.Claims.existsForLargeGap N p q hp hq (a v) (b v) (hab v).1
    (hab v).2 (hgap v) (JA v) (JB v) (A v) (B v) (hA v) (hB v) (hAi v).1 (hAi v).2 (hBi v).1 (hBi v).2 hG hc hR
  choose F hFs hF0 hFsq hFcov hFeq using hex
  refine ⟨prodFun F, prodFun_ne_zero hF0, ?_⟩
  refine (isArchimedeanSolution_iff hG hc hR a b A B _).2
    ⟨(isSmoothOnPower_iff hG _).2 fun m => clsP_prodFun hG hc m F hFs,
      isSquareIntegrableOnPower_prodFun hG hc F hFsq (clsP_prodFun hG hc 0 F hFs), fun v g y => ?_⟩
  rw [slice_prodFun]
  exact ⟨isCovariant_smul (A v) (B v) _ (hFcov v), isSmooth_smul hG hc _ (hFs v),
    satisfiesEquations_smul hG hc hR (a v) (b v) (A v) (B v) _ (hFs v) _ (hFeq v)⟩

end TheoryLayer.Proofs.ArchimedeanDiscreteSeries
