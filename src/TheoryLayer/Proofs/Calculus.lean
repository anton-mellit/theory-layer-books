import Mathlib
import TheoryLayer.Books.Calculus
import TheoryLayer.Proofs.LinearAlgebra
import TheoryLayer.Proofs.Topology2
import TheoryLayer.Proofs.ExpLog
import TheoryLayer.Proofs.Calculus.Partial

/-!
# Proofs for the book `TheoryLayer.Books.Calculus`

Untrusted proof code. The book assumes the claims of the books `Fields` and `Topology`; the assumptions are provided
from their proofs (the scoped instances `assumeFields` and `assumeTopology1`).

Everything is transported to Mathlib along the isomorphism `realEquiv N.R : N.R ≃+*o ℝ`. A vector `v : I → N.R`
becomes `toReal N v : I → ℝ`, a subset `U` of `I → N.R` becomes the set `realSet N U` of `I → ℝ`, a function `g` on `U`
becomes the function `realFun N U g` on `I → ℝ` (equal to `0` outside `realSet N U`), a map `f` on `U` into `J → N.R`
becomes `realMap N U f`, and a matrix `A` becomes the continuous linear map `realCLM N A`. The bridge lemmas:

* `isOpenInVectors_iff`: `IsOpenInVectors N U ↔ IsOpen (realSet N U)`;
* `isContinuousFunction_iff`: `IsContinuousFunction N U g ↔ ContinuousOn (realFun N U g) (realSet N U)`;
* `hasPartialDerivativeAt_iff`, `hasPartialDerivativeAt_iff_of_isOpen`: the book's partial derivative is the derivative
  of `t ↦ realFun N U g (Function.update x i t)`;
* `hasDerivativeAt_iff`, `hasDerivativeAt_iff_of_isOpen`: the book's derivative is Mathlib's `HasFDerivWithinAt`, and
  `HasFDerivAt` on an open subset;
* `isOfClass_iff`, `isSmoothFunction_iff`, `isSmooth_iff`: the book's classes `Cᵏ` and smooth functions and maps are
  Mathlib's `ContDiffOn` on an open set.

The claims of the book follow from Mathlib.
-/

noncomputable section

namespace TheoryLayer.Proofs.Calculus

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (apply)
open TheoryLayer.Topology (subsetSpace functionSpace realSpace)
open TheoryLayer.Calculus (vectorSpace IsOpenInVectors IsContinuousFunction HasPartialDerivativeAt
  IsPartialDerivative IsClasses IsOfClass IsSmoothFunction IsSmooth BoundedBy HasDerivativeAt IsDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.Topology1 (toMathlib continuous_iff)
open TheoryLayer.Proofs.Topology2 (toMathlib_subsetSpace toMathlib_functionSpace toMathlib_realSpace)
open scoped TheoryLayer.Proofs.Topology2
open scoped ContDiff _root_.Topology

/-! ## The transport to `ℝ` -/

section Transport

variable (N : NumberSystem) {I J L : Type}

/-- A vector over the book's real numbers as a vector over `ℝ`. -/
noncomputable def toReal (v : I → N.R) : I → ℝ := fun i => realEquiv N.R (v i)

/-- A vector over `ℝ` as a vector over the book's real numbers. -/
noncomputable def ofReal (x : I → ℝ) : I → N.R := fun i => (realEquiv N.R).symm (x i)

@[simp] theorem toReal_ofReal (x : I → ℝ) : toReal N (ofReal N x) = x :=
  funext fun i => (realEquiv N.R).apply_symm_apply (x i)

@[simp] theorem ofReal_toReal (v : I → N.R) : ofReal N (toReal N v) = v :=
  funext fun i => (realEquiv N.R).symm_apply_apply (v i)

theorem toReal_apply (v : I → N.R) (i : I) : toReal N v i = realEquiv N.R (v i) := rfl

theorem toReal_injective : Function.Injective (toReal N (I := I)) := fun v w h => by
  rw [← ofReal_toReal N v, h, ofReal_toReal]

/-- A subset of `I → N.R` as a set of `I → ℝ`. -/
def realSet (U : Subset (I → N.R)) : Set (I → ℝ) := {x | U (ofReal N x)}

theorem mem_realSet (U : Subset (I → N.R)) (x : I → ℝ) : x ∈ realSet N U ↔ U (ofReal N x) := Iff.rfl

@[simp] theorem toReal_mem_realSet (U : Subset (I → N.R)) (v : I → N.R) : toReal N v ∈ realSet N U ↔ U v := by
  rw [mem_realSet, ofReal_toReal]

/-- Every point of `realSet N U` comes from a point of `U`. -/
theorem exists_elem {U : Subset (I → N.R)} {x : I → ℝ} (hx : x ∈ realSet N U) :
    ∃ y : Elem U, toReal N y.val = x :=
  ⟨⟨ofReal N x, hx⟩, toReal_ofReal N x⟩

open Classical in
/-- A function on the subset `U` as a function on `I → ℝ`; it is `0` outside `realSet N U`. -/
noncomputable def realFun (U : Subset (I → N.R)) (g : Elem U → N.R) : (I → ℝ) → ℝ :=
  fun x => if h : U (ofReal N x) then realEquiv N.R (g ⟨ofReal N x, h⟩) else 0

/-- A map on the subset `U` into `J → N.R` as a map from `I → ℝ` to `J → ℝ`. -/
noncomputable def realMap (U : Subset (I → N.R)) (f : Elem U → J → N.R) : (I → ℝ) → (J → ℝ) :=
  fun x j => realFun N U (fun y => f y j) x

theorem realFun_of_mem (U : Subset (I → N.R)) (g : Elem U → N.R) {x : I → ℝ} (h : U (ofReal N x)) :
    realFun N U g x = realEquiv N.R (g ⟨ofReal N x, h⟩) := by
  simp [realFun, h]

@[simp] theorem realFun_toReal (U : Subset (I → N.R)) (g : Elem U → N.R) (x : Elem U) :
    realFun N U g (toReal N x.val) = realEquiv N.R (g x) := by
  have h : U (ofReal N (toReal N x.val)) := by rw [ofReal_toReal]; exact x.mem
  rw [realFun_of_mem N U g h]
  congr 2
  exact TheoryLayer.Proofs.Fields.Elem.ext' (ofReal_toReal N x.val)

@[simp] theorem realMap_toReal (U : Subset (I → N.R)) (f : Elem U → J → N.R) (x : Elem U) :
    realMap N U f (toReal N x.val) = toReal N (f x) :=
  funext fun j => realFun_toReal N U (fun y => f y j) x

theorem realMap_apply (U : Subset (I → N.R)) (f : Elem U → J → N.R) (x : I → ℝ) (j : J) :
    realMap N U f x j = realFun N U (fun y => f y j) x := rfl

/-! ## Topology -/

/-- The book's space `ℝᴵ` has the topology induced from `I → ℝ`. -/
theorem toMathlib_vectorSpace (I : Type) :
    @toMathlib (I → N.R) (vectorSpace N I) =
      TopologicalSpace.induced (toReal N) (inferInstance : _root_.TopologicalSpace (I → ℝ)) := by
  show @toMathlib (I → N.R) (@functionSpace _ I N.R (realSpace N)) = _
  rw [toMathlib_functionSpace, toMathlib_realSpace]
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
  rfl

/-- **The book's open subsets of `ℝᴵ` are the open sets of `I → ℝ`.** -/
theorem isOpenInVectors_iff (U : Subset (I → N.R)) : IsOpenInVectors N U ↔ IsOpen (realSet N U) := by
  show @_root_.IsOpen (I → N.R) (@toMathlib (I → N.R) (vectorSpace N I)) {x | U x} ↔ _
  rw [toMathlib_vectorSpace, isOpen_induced_iff]
  constructor
  · rintro ⟨t, ht, h⟩
    have : realSet N U = t := by
      ext x
      have : (toReal N (ofReal N x) ∈ t) ↔ U (ofReal N x) := Set.ext_iff.1 h (ofReal N x)
      rw [toReal_ofReal] at this
      exact this.symm
    rwa [this]
  · intro h
    exact ⟨realSet N U, h, Set.ext fun v => toReal_mem_realSet N U v⟩

/-- **The book's continuous functions on a subset of `ℝᴵ` are Mathlib's.** -/
theorem isContinuousFunction_iff (U : Subset (I → N.R)) (g : Elem U → N.R) :
    IsContinuousFunction N U g ↔ ContinuousOn (realFun N U g) (realSet N U) := by
  show @TheoryLayer.Topology.Continuous (Elem U) N.R (@subsetSpace _ _ (vectorSpace N I) U) (realSpace N) g ↔ _
  rw [@continuous_iff (Elem U) N.R (@subsetSpace _ _ (vectorSpace N I) U) (realSpace N) g,
    @toMathlib_subsetSpace _ (vectorSpace N I) U, toMathlib_realSpace, toMathlib_vectorSpace,
    continuous_induced_rng, induced_compose, continuousOn_iff_continuous_domRestrict]
  constructor
  · intro h
    have hψ : @_root_.Continuous (realSet N U) (Elem U) _
        (TopologicalSpace.induced (toReal N ∘ Elem.val) inferInstance)
        (fun x => (⟨ofReal N x.1, x.2⟩ : Elem U)) := by
      rw [continuous_induced_rng]
      have : (toReal N ∘ Elem.val) ∘ (fun x : realSet N U => (⟨ofReal N x.1, x.2⟩ : Elem U)) = Subtype.val :=
        funext fun x => toReal_ofReal N x.1
      rw [this]
      exact continuous_subtype_val
    have := @_root_.Continuous.comp _ _ _ _
      (TopologicalSpace.induced (toReal N ∘ Elem.val) inferInstance) _ _ _ h hψ
    refine this.congr fun x => ?_
    exact (realFun_of_mem N U g x.2).symm
  · intro h
    have hφ : @_root_.Continuous (Elem U) (realSet N U)
        (TopologicalSpace.induced (toReal N ∘ Elem.val) inferInstance) _
        (fun x => ⟨toReal N x.val, (toReal_mem_realSet N U x.val).2 x.mem⟩) :=
      @_root_.Continuous.subtype_mk _ _ _ (TopologicalSpace.induced (toReal N ∘ Elem.val) inferInstance) _ _
        continuous_induced_dom _
    have e1 : (realSet N U).domRestrict (realFun N U g) ∘
        (fun x : Elem U => (⟨toReal N x.val, (toReal_mem_realSet N U x.val).2 x.mem⟩ : realSet N U)) =
        realEquiv N.R ∘ g := funext fun x => realFun_toReal N U g x
    rw [← e1]
    exact @_root_.Continuous.comp _ _ _
      (TopologicalSpace.induced (toReal N ∘ Elem.val) inferInstance) _ _ _ _ h hφ

/-- A map into `ℝᴶ` is continuous if and only if its coordinates are continuous functions. -/
theorem continuous_iff_forall (U : Subset (I → N.R)) (f : Elem U → J → N.R) :
    @TheoryLayer.Topology.Continuous (Elem U) (J → N.R) (@subsetSpace _ _ (vectorSpace N I) U) (vectorSpace N J) f ↔
      ∀ j, IsContinuousFunction N U fun x => f x j :=
  @TheoryLayer.Proofs.Topology2.continuousIntoFunctions (Elem U) J N.R
    (@subsetSpace _ _ (vectorSpace N I) U) (realSpace N) f

/-! ## Inequalities along `realEquiv` -/

theorem map_le (a b : N.R) : a ≤ b ↔ realEquiv N.R a ≤ realEquiv N.R b := (map_le_map_iff _).symm

theorem map_lt (a b : N.R) : a < b ↔ realEquiv N.R a < realEquiv N.R b := (map_lt_map_iff _).symm

theorem symm_pos {ε : ℝ} (h : 0 < ε) : 0 < (realEquiv N.R).symm ε := by
  rw [map_lt, map_zero, OrderRingIso.apply_symm_apply]; exact h

theorem map_pos' {ε : N.R} (h : 0 < ε) : 0 < realEquiv N.R ε := by
  rw [map_lt, map_zero] at h; exact h

/-! ## Partial derivatives -/

/-- The book's partial derivative, with `ε`, `δ` and `c` in `ℝ`. -/
theorem hasPartialDerivativeAt_real (U : Subset (I → N.R)) (g : Elem U → N.R) (i : I) (x : Elem U) (a : N.R) :
    HasPartialDerivativeAt N U g i x a ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (y : Elem U) (c : ℝ), c < δ → (∀ j, ¬ j = i → y.val j = x.val j) →
        |realEquiv N.R (y.val i) - realEquiv N.R (x.val i)| ≤ c →
        |realEquiv N.R (g y) - realEquiv N.R (g x) -
          realEquiv N.R a * (realEquiv N.R (y.val i) - realEquiv N.R (x.val i))| ≤ ε * c := by
  show (∀ ε : N.R, 0 < ε → ∃ δ : N.R, 0 < δ ∧ ∀ (y : Elem U) (c : N.R), 0 ≤ c → c < δ →
    (∀ j, ¬ j = i → y.val j = x.val j) → (-c ≤ y.val i + -x.val i ∧ y.val i + -x.val i ≤ c) →
    -(ε * c) ≤ g y + -g x + -(a * (y.val i + -x.val i)) ∧ g y + -g x + -(a * (y.val i + -x.val i)) ≤ ε * c) ↔ _
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h _ (symm_pos N hε)
    refine ⟨realEquiv N.R δ, map_pos' N hδ, fun y c hcδ hj hyc => ?_⟩
    have hc0 : 0 ≤ c := (abs_nonneg _).trans hyc
    rw [abs_le] at hyc
    have := H y ((realEquiv N.R).symm c)
      (by rw [map_le, map_zero, OrderRingIso.apply_symm_apply]; exact hc0)
      (by rw [map_lt, OrderRingIso.apply_symm_apply]; exact hcδ) hj
      (by
        rw [map_le, map_le]
        simp only [map_add, map_neg, OrderRingIso.apply_symm_apply]
        constructor <;> linarith [hyc.1, hyc.2])
    rw [map_le, map_le] at this
    simp only [map_add, map_neg, map_mul, OrderRingIso.apply_symm_apply] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h _ (map_pos' N hε)
    refine ⟨(realEquiv N.R).symm δ, symm_pos N hδ, fun y c hc hcδ hj hyc => ?_⟩
    rw [map_le, map_le] at hyc
    simp only [map_add, map_neg] at hyc
    have := H y (realEquiv N.R c)
      (by rw [map_lt, OrderRingIso.apply_symm_apply] at hcδ; exact hcδ) hj
      (by rw [abs_le]; constructor <;> linarith [hyc.1, hyc.2])
    rw [abs_le] at this
    rw [map_le, map_le]
    simp only [map_add, map_neg, map_mul]
    constructor <;> linarith [this.1, this.2]

/-- **The book's partial derivative is the derivative along the coordinate**, within the set of points of the
coordinate line which lie in the subset. -/
theorem hasPartialDerivativeAt_iff [DecidableEq I] (U : Subset (I → N.R)) (g : Elem U → N.R) (i : I) (x : Elem U)
    (a : N.R) :
    HasPartialDerivativeAt N U g i x a ↔
      HasDerivWithinAt (fun t => realFun N U g (Function.update (toReal N x.val) i t)) (realEquiv N.R a)
        {t | Function.update (toReal N x.val) i t ∈ realSet N U} (toReal N x.val i) := by
  rw [hasPartialDerivativeAt_real, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff, Set.mem_ofPred_eq, Real.dist_eq,
    Real.norm_eq_abs, smul_eq_mul, Function.update_eq_self, realFun_toReal]
  refine forall₂_congr fun ε hε => exists_congr fun δ => and_congr_right fun hδ => ?_
  constructor
  · intro H t ht hmem
    have h1 : realEquiv N.R (ofReal N (Function.update (toReal N x.val) i t) i) = t := by
      simp [ofReal]
    have := H ⟨_, hmem⟩ |t - toReal N x.val i| ht
      (fun j hj => by
        show (realEquiv N.R).symm (Function.update (toReal N x.val) i t j) = x.val j
        rw [Function.update_of_ne hj]
        exact (realEquiv N.R).symm_apply_apply _)
      (by rw [h1]; exact le_rfl)
    rw [h1] at this
    rw [realFun_of_mem N U g hmem]
    convert this using 2
    rw [toReal_apply]; ring
  · intro H y c hcδ hj hyc
    have hup : Function.update (toReal N x.val) i (realEquiv N.R (y.val i)) = toReal N y.val := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [toReal]
      · rw [Function.update_of_ne hji, toReal_apply, toReal_apply, hj j hji]
    have := @H (realEquiv N.R (y.val i)) (lt_of_le_of_lt hyc hcδ) (by rw [hup]; simpa using y.mem)
    rw [hup, realFun_toReal] at this
    calc _ = |realEquiv N.R (g y) - realEquiv N.R (g x) -
          (realEquiv N.R (y.val i) - toReal N x.val i) * realEquiv N.R a| := by
            rw [toReal_apply]; congr 1; ring
      _ ≤ ε * |realEquiv N.R (y.val i) - toReal N x.val i| := this
      _ ≤ ε * c := mul_le_mul_of_nonneg_left hyc hε.le

/-- **On an open subset, the book's partial derivative is the derivative of `t ↦ g (x with x i := t)`.** -/
theorem hasPartialDerivativeAt_iff_of_isOpen [DecidableEq I] {U : Subset (I → N.R)} (hU : IsOpen (realSet N U))
    (g : Elem U → N.R) (i : I) (x : Elem U) (a : N.R) :
    HasPartialDerivativeAt N U g i x a ↔
      HasDerivAt (fun t => realFun N U g (Function.update (toReal N x.val) i t)) (realEquiv N.R a)
        (toReal N x.val i) := by
  rw [hasPartialDerivativeAt_iff]
  have hnhds : {t | Function.update (toReal N x.val) i t ∈ realSet N U} ∈ 𝓝 (toReal N x.val i) := by
    have hc : _root_.Continuous fun t : ℝ => Function.update (toReal N x.val) i t :=
      continuous_const.update i continuous_id
    refine (hU.preimage hc).mem_nhds ?_
    show Function.update (toReal N x.val) i (toReal N x.val i) ∈ realSet N U
    rw [Function.update_eq_self]
    simpa using x.mem
  exact ⟨fun h => h.hasDerivAt hnhds, fun h => h.hasDerivWithinAt⟩

/-! ## The derivative -/

/-- A matrix over the book's real numbers as a matrix over `ℝ`. -/
noncomputable def realMatrix (A : J → I → N.R) : Matrix J I ℝ := Matrix.of fun j i => realEquiv N.R (A j i)

theorem realMatrix_apply (A : J → I → N.R) (j : J) (i : I) : realMatrix N A j i = realEquiv N.R (A j i) := rfl

/-- A matrix over the book's real numbers as a continuous linear map from `I → ℝ` to `J → ℝ`. -/
noncomputable def realCLM [Fintype I] [DecidableEq I] (A : J → I → N.R) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (realMatrix N A))

theorem realCLM_apply [Fintype I] [DecidableEq I] (A : J → I → N.R) (v : I → ℝ) :
    realCLM N A v = (realMatrix N A).mulVec v := by
  simp [realCLM]

theorem realCLM_apply_apply [Fintype I] [DecidableEq I] (A : J → I → N.R) (v : I → ℝ) (j : J) :
    realCLM N A v j = ∑ i, realEquiv N.R (A j i) * v i := by
  rw [realCLM_apply]; rfl

theorem realCLM_single [Fintype I] [DecidableEq I] (A : J → I → N.R) (i : I) (j : J) :
    realCLM N A (Pi.single i 1) j = realEquiv N.R (A j i) := by
  rw [realCLM_apply, Matrix.mulVec_single_one]; rfl

theorem realCLM_injective [Fintype I] [DecidableEq I] {A B : J → I → N.R} (h : realCLM N A = realCLM N B) :
    A = B := by
  funext j i
  have h1 := realCLM_single N A i j
  rw [h, realCLM_single] at h1
  exact (realEquiv N.R).injective h1.symm

/-- The continuous linear map of the matrix with given entries in `ℝ`. -/
theorem realCLM_eq [Fintype I] [DecidableEq I] (A : J → I → N.R) (L : (I → ℝ) →L[ℝ] (J → ℝ))
    (h : ∀ j i, realEquiv N.R (A j i) = L (Pi.single i 1) j) : realCLM N A = L := by
  have : realMatrix N A = LinearMap.toMatrix' (L : (I → ℝ) →ₗ[ℝ] (J → ℝ)) := by
    ext j i
    rw [LinearMap.toMatrix'_apply, realMatrix_apply, h]
    rfl
  ext v j
  rw [realCLM_apply, this, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- **The book's application of a matrix to a vector is the continuous linear map.** -/
theorem toReal_apply_matrix [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] (A : J → I → N.R)
    (v : I → N.R) : toReal N (apply A v) = realCLM N A (toReal N v) := by
  funext j
  rw [realCLM_apply_apply]
  have h : apply A v j = ∑ i, A j i * v i := sum_eq_sum (K := N.R) _
  rw [toReal_apply, h, map_sum]
  simp only [map_mul, toReal_apply]

theorem toReal_sub (v w : I → N.R) : toReal N (TheoryLayer.Calculus.sub v w) = toReal N v - toReal N w := by
  funext i
  show realEquiv N.R (v i + -w i) = _
  simp [toReal, sub_eq_add_neg]

/-- **The book's bound on a vector is a bound on the sup norm.** -/
theorem boundedBy_iff [Fintype I] (v : I → N.R) (c : N.R) (hc : 0 ≤ realEquiv N.R c) :
    BoundedBy v c ↔ ‖toReal N v‖ ≤ realEquiv N.R c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  refine forall_congr' fun i => ?_
  show (-c ≤ v i ∧ v i ≤ c) ↔ _
  rw [Real.norm_eq_abs, abs_le, map_le, map_le, map_neg]
  rfl

/-- The book's derivative, with `ε`, `δ` and `c` in `ℝ` and the sup norm. -/
theorem hasDerivativeAt_real [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] [Fintype J]
    (U : Subset (I → N.R)) (f : Elem U → J → N.R) (x : Elem U) (A : J → I → N.R) :
    HasDerivativeAt N U f x A ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (y : Elem U) (c : ℝ), c < δ →
        ‖toReal N y.val - toReal N x.val‖ ≤ c →
        ‖toReal N (f y) - toReal N (f x) - realCLM N A (toReal N y.val - toReal N x.val)‖ ≤ ε * c := by
  show (∀ ε : N.R, 0 < ε → ∃ δ : N.R, 0 < δ ∧ ∀ (y : Elem U) (c : N.R), 0 ≤ c → c < δ →
    BoundedBy (TheoryLayer.Calculus.sub y.val x.val) c →
    BoundedBy (TheoryLayer.Calculus.sub (TheoryLayer.Calculus.sub (f y) (f x))
      (apply A (TheoryLayer.Calculus.sub y.val x.val))) (ε * c)) ↔ _
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h _ (symm_pos N hε)
    refine ⟨realEquiv N.R δ, map_pos' N hδ, fun y c hcδ hyc => ?_⟩
    have hc0 : 0 ≤ c := (norm_nonneg _).trans hyc
    have hc0' : 0 ≤ realEquiv N.R ((realEquiv N.R).symm c) := by
      rw [OrderRingIso.apply_symm_apply]; exact hc0
    have := H y ((realEquiv N.R).symm c)
      (by rw [map_le, map_zero]; exact hc0')
      (by rw [map_lt, OrderRingIso.apply_symm_apply]; exact hcδ)
      (by rw [boundedBy_iff N _ _ hc0', toReal_sub, OrderRingIso.apply_symm_apply]; exact hyc)
    rw [boundedBy_iff N _ _ (by
      rw [map_mul, OrderRingIso.apply_symm_apply, OrderRingIso.apply_symm_apply]
      exact mul_nonneg hε.le hc0)] at this
    rw [toReal_sub, toReal_sub, toReal_apply_matrix, toReal_sub, map_mul, OrderRingIso.apply_symm_apply,
      OrderRingIso.apply_symm_apply] at this
    exact this
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h _ (map_pos' N hε)
    refine ⟨(realEquiv N.R).symm δ, symm_pos N hδ, fun y c hc hcδ hyc => ?_⟩
    have hc0 : 0 ≤ realEquiv N.R c := by rw [map_le, map_zero] at hc; exact hc
    rw [boundedBy_iff N _ _ hc0, toReal_sub] at hyc
    have := H y (realEquiv N.R c)
      (by rw [map_lt, OrderRingIso.apply_symm_apply] at hcδ; exact hcδ) hyc
    rw [boundedBy_iff N _ _ (by rw [map_mul]; exact mul_nonneg (map_pos' N hε).le hc0),
      toReal_sub, toReal_sub, toReal_apply_matrix, toReal_sub, map_mul]
    exact this

/-- **The book's derivative is Mathlib's derivative within the subset**, for the sup norm. -/
theorem hasDerivativeAt_iff [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] [Fintype J]
    (U : Subset (I → N.R)) (f : Elem U → J → N.R) (x : Elem U) (A : J → I → N.R) :
    HasDerivativeAt N U f x A ↔
      HasFDerivWithinAt (realMap N U f) (realCLM N A) (realSet N U) (toReal N x.val) := by
  rw [hasDerivativeAt_real, hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff, dist_eq_norm, realMap_toReal]
  refine forall₂_congr fun ε hε => exists_congr fun δ => and_congr_right fun hδ => ?_
  constructor
  · intro H y' hy' hmem
    obtain ⟨y, rfl⟩ := exists_elem N hmem
    rw [realMap_toReal]
    exact H y _ hy' le_rfl
  · intro H y c hcδ hyc
    have := @H (toReal N y.val) (lt_of_le_of_lt hyc hcδ) (by simpa using y.mem)
    rw [realMap_toReal] at this
    exact this.trans (mul_le_mul_of_nonneg_left hyc hε.le)

/-- **On an open subset, the book's derivative is Mathlib's `HasFDerivAt`**, for the sup norm. -/
theorem hasDerivativeAt_iff_of_isOpen [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] [Fintype J]
    {U : Subset (I → N.R)} (hU : IsOpen (realSet N U)) (f : Elem U → J → N.R) (x : Elem U) (A : J → I → N.R) :
    HasDerivativeAt N U f x A ↔ HasFDerivAt (realMap N U f) (realCLM N A) (toReal N x.val) := by
  rw [hasDerivativeAt_iff]
  have hnhds : realSet N U ∈ 𝓝 (toReal N x.val) := hU.mem_nhds (by simpa using x.mem)
  exact ⟨fun h => h.hasFDerivAt hnhds, fun h => h.hasFDerivWithinAt⟩

/-! ## Functions of class `Cᵏ` and smooth functions -/

/-- On an open subset: all partial derivatives of `g` exist and are of class `C^n` if and only if `g` is of class
`C^(n+1)`. -/
theorem partials_iff [Fintype I] {U : Subset (I → N.R)} (hU : IsOpen (realSet N U)) (g : Elem U → N.R) (n : ℕ) :
    (∀ i, ∃ g', IsPartialDerivative N U g i g' ∧ ContDiffOn ℝ n (realFun N U g') (realSet N U)) ↔
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (realFun N U g) (realSet N U) := by
  classical
  rw [contDiffOn_succ_iff_partials hU]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨g', hg', hc⟩
    refine ⟨realFun N U g', fun x' hx' => ?_, hc⟩
    obtain ⟨x, rfl⟩ := exists_elem N hx'
    rw [realFun_toReal]
    exact (hasPartialDerivativeAt_iff_of_isOpen N hU g i x (g' x)).1 (hg' x)
  · rintro ⟨p, hp, hc⟩
    refine ⟨fun x => (realEquiv N.R).symm (p (toReal N x.val)), fun x => ?_, hc.congr fun x' hx' => ?_⟩
    · rw [hasPartialDerivativeAt_iff_of_isOpen N hU, OrderRingIso.apply_symm_apply]
      exact hp _ (by simpa using x.mem)
    · obtain ⟨x, rfl⟩ := exists_elem N hx'
      rw [realFun_toReal, OrderRingIso.apply_symm_apply]

/-- For every family `C` of classes in the sense of the book, on an open subset, `C n` consists of the functions of
class `C^n`. -/
theorem mem_classes_iff [Fintype I] {U : Subset (I → N.R)} (hU : IsOpen (realSet N U))
    {C : N.Z → Subset (Elem U → N.R)} (hC : IsClasses N U C) (n : ℕ) (g : Elem U → N.R) :
    C (n : N.Z) g ↔ ContDiffOn ℝ n (realFun N U g) (realSet N U) := by
  induction n generalizing g with
  | zero =>
    have h0 : ((0 : ℕ) : N.Z) = Arithmetic.zero := Nat.cast_zero
    have h0' : ((0 : ℕ) : WithTop ℕ∞) = 0 := by simp
    rw [h0, h0']
    exact (hC.1 g).trans ((isContinuousFunction_iff N U g).trans contDiffOn_zero.symm)
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : N.Z) = Arithmetic.add (n : N.Z) Arithmetic.one := Nat.cast_succ n
    rw [h1, hC.2 (n : N.Z) (Nat.cast_nonneg n : (0 : N.Z) ≤ n) g, ← partials_iff N hU g n]
    exact forall_congr' fun i => exists_congr fun g' => and_congr_right fun _ => ih g'

/-- On an open subset there is a family of classes in the sense of the book. -/
theorem exists_isClasses [Fintype I] {U : Subset (I → N.R)} (hU : IsOpen (realSet N U)) :
    ∃ C, IsClasses N U C := by
  let C : N.Z → Subset (Elem U → N.R) := fun k g =>
    ∃ n : ℕ, k = n ∧ ContDiffOn ℝ n (realFun N U g) (realSet N U)
  have hCn : ∀ (n : ℕ) g, C n g ↔ ContDiffOn ℝ n (realFun N U g) (realSet N U) := fun n g =>
    ⟨fun ⟨m, hm, h⟩ => by rw [Nat.cast_injective hm]; exact h, fun h => ⟨n, rfl, h⟩⟩
  refine ⟨C, fun g => ?_, fun k hk g => ?_⟩
  · have h0 : (Arithmetic.zero : N.Z) = ((0 : ℕ) : N.Z) := Nat.cast_zero.symm
    have h0' : ((0 : ℕ) : WithTop ℕ∞) = 0 := by simp
    show C Arithmetic.zero g ↔ _
    rw [h0, hCn, h0']
    exact contDiffOn_zero.trans (isContinuousFunction_iff N U g).symm
  · obtain ⟨n, rfl⟩ := exists_natCast_of_nonneg k hk
    have h1 : Arithmetic.add (n : N.Z) Arithmetic.one = ((n + 1 : ℕ) : N.Z) := (Nat.cast_succ n).symm
    show C (Arithmetic.add (n : N.Z) Arithmetic.one) g ↔ _
    rw [h1, hCn, ← partials_iff N hU g n]
    exact forall_congr' fun i => exists_congr fun g' => and_congr_right fun _ => (hCn n g').symm

/-- **The book's functions of class `Cᵏ` are Mathlib's**, for `k` a natural number: `g` is of class `Cᵏ` on `U` if and
only if `realSet N U` is open and `realFun N U g` is `ContDiffOn ℝ k` on it. -/
theorem isOfClass_iff [Fintype I] (n : ℕ) (U : Subset (I → N.R)) (g : Elem U → N.R) :
    IsOfClass N (n : N.Z) U g ↔ IsOpen (realSet N U) ∧ ContDiffOn ℝ n (realFun N U g) (realSet N U) := by
  show ((0 : N.Z) ≤ n ∧ IsOpenInVectors N U ∧ ∃ C, IsClasses N U C ∧ C n g) ↔ _
  rw [isOpenInVectors_iff]
  constructor
  · rintro ⟨-, hU, C, hC, h⟩
    exact ⟨hU, (mem_classes_iff N hU hC n g).1 h⟩
  · rintro ⟨hU, h⟩
    obtain ⟨C, hC⟩ := exists_isClasses N hU
    exact ⟨Nat.cast_nonneg n, hU, C, hC, (mem_classes_iff N hU hC n g).2 h⟩

/-- **The book's smooth functions are Mathlib's**: `g` is smooth on `U` if and only if `realSet N U` is open and
`realFun N U g` is `ContDiffOn ℝ ∞` on it. -/
theorem isSmoothFunction_iff [Fintype I] (U : Subset (I → N.R)) (g : Elem U → N.R) :
    IsSmoothFunction N U g ↔ IsOpen (realSet N U) ∧ ContDiffOn ℝ ∞ (realFun N U g) (realSet N U) := by
  show (IsOpenInVectors N U ∧ ∀ k : N.Z, (0 : N.Z) ≤ k → IsOfClass N k U g) ↔ _
  rw [isOpenInVectors_iff, contDiffOn_infty]
  constructor
  · rintro ⟨hU, h⟩
    exact ⟨hU, fun n => ((isOfClass_iff N n U g).1 (h n (Nat.cast_nonneg n))).2⟩
  · rintro ⟨hU, h⟩
    refine ⟨hU, fun k hk => ?_⟩
    obtain ⟨n, rfl⟩ := exists_natCast_of_nonneg k hk
    exact (isOfClass_iff N n U g).2 ⟨hU, h n⟩

/-- **The book's smooth maps are Mathlib's**: `f` is smooth on `U` if and only if `realSet N U` is open and
`realMap N U f` is `ContDiffOn ℝ ∞` on it. -/
theorem isSmooth_iff [Fintype I] [Fintype J] (U : Subset (I → N.R)) (f : Elem U → J → N.R) :
    IsSmooth N U f ↔ IsOpen (realSet N U) ∧ ContDiffOn ℝ ∞ (realMap N U f) (realSet N U) := by
  show (IsOpenInVectors N U ∧ ∀ j, IsSmoothFunction N U fun x => f x j) ↔ _
  rw [isOpenInVectors_iff, contDiffOn_pi]
  constructor
  · rintro ⟨hU, h⟩
    exact ⟨hU, fun j => ((isSmoothFunction_iff N U _).1 (h j)).2⟩
  · rintro ⟨hU, h⟩
    exact ⟨hU, fun j => (isSmoothFunction_iff N U _).2 ⟨hU, h j⟩⟩

end Transport

/-! ## The claims -/

section Claims

variable (N : NumberSystem)

theorem derivativeUnique : TheoryLayer.Calculus.DerivativeUnique N := by
  intro I J _ _ U f x A A' hU h h'
  classical
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [isOpenInVectors_iff] at hU
  rw [hasDerivativeAt_iff_of_isOpen N hU] at h h'
  exact realCLM_injective N (h.unique h')

theorem smoothHasDerivative : TheoryLayer.Calculus.SmoothHasDerivative N := by
  intro I J _ _ U f hf
  classical
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨hU, hc⟩ := (isSmooth_iff N U f).1 hf
  have hd : ∀ x : Elem U, HasFDerivAt (realMap N U f) (fderiv ℝ (realMap N U f) (toReal N x.val))
      (toReal N x.val) := fun x =>
    (((hc.differentiableOn (by simp)) _ (by simpa using x.mem)).differentiableAt
      (hU.mem_nhds (by simpa using x.mem))).hasFDerivAt
  let D : Elem U → J → I → N.R := fun x j i =>
    (realEquiv N.R).symm (fderiv ℝ (realMap N U f) (toReal N x.val) (Pi.single i 1) j)
  have hD : ∀ x, realCLM N (D x) = fderiv ℝ (realMap N U f) (toReal N x.val) := fun x =>
    realCLM_eq N _ _ fun j i => OrderRingIso.apply_symm_apply _ _
  refine ⟨D, fun x => ?_, fun j i x => ?_⟩
  · rw [hasDerivativeAt_iff_of_isOpen N hU, hD]
    exact hd x
  · rw [hasPartialDerivativeAt_iff_of_isOpen N hU]
    have h1 : HasFDerivAt (fun y => realMap N U f y j)
        ((ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ (realMap N U f) (toReal N x.val)))
        (Function.update (toReal N x.val) i (toReal N x.val i)) := by
      rw [Function.update_eq_self]
      exact (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp _ (hd x)
    have h2 : HasDerivAt (fun t => realFun N U (fun x => f x j) (Function.update (toReal N x.val) i t)) _
        (toReal N x.val i) :=
      h1.comp_hasDerivAt (toReal N x.val i) (hasDerivAt_update (toReal N x.val) i (toReal N x.val i))
    convert h2 using 1
    show realEquiv N.R (D x j i) = _
    simp [D]

theorem smoothContinuous : TheoryLayer.Calculus.SmoothContinuous N := by
  intro I J _ _ U f hf
  have := finite_of_finite I
  let := Fintype.ofFinite I
  show @TheoryLayer.Topology.Continuous (Elem U) (J → N.R) (@subsetSpace _ _ (vectorSpace N I) U)
    (vectorSpace N J) f
  rw [continuous_iff_forall]
  intro j
  rw [isContinuousFunction_iff]
  exact ((isSmoothFunction_iff N U _).1 (hf.2 j)).2.continuousOn

theorem linearSmooth : TheoryLayer.Calculus.LinearSmooth N := by
  intro I J _ _ U A hU
  classical
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [isOpenInVectors_iff] at hU
  rw [isSmooth_iff]
  refine ⟨hU, (realCLM N A).contDiff.contDiffOn.congr fun x' hx' => ?_⟩
  obtain ⟨x, rfl⟩ := exists_elem N hx'
  rw [realMap_toReal, toReal_apply_matrix]

theorem compSmooth : TheoryLayer.Calculus.CompSmooth N := by
  intro I J L _ _ _ U V f g h hf hg
  have := finite_of_finite I
  have := finite_of_finite J
  have := finite_of_finite L
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite L
  obtain ⟨hU, hfc⟩ := (isSmooth_iff N U f).1 hf
  obtain ⟨hV, hgc⟩ := (isSmooth_iff N V g).1 hg
  rw [isSmooth_iff]
  have hmaps : Set.MapsTo (realMap N U f) (realSet N U) (realSet N V) := by
    intro x' hx'
    obtain ⟨x, rfl⟩ := exists_elem N hx'
    rw [realMap_toReal]
    simpa using h x
  refine ⟨hU, (hgc.comp hfc hmaps).congr fun x' hx' => ?_⟩
  obtain ⟨x, rfl⟩ := exists_elem N hx'
  show realMap N U _ (toReal N x.val) = realMap N V g (realMap N U f (toReal N x.val))
  rw [realMap_toReal, realMap_toReal]
  exact (realMap_toReal N V g ⟨f x, h x⟩).symm

end Claims

/-- The claims of the book `TheoryLayer.Books.Calculus`. -/
theorem claims : TheoryLayer.Calculus.Claims where
  fields := assumeFields
  topology := TheoryLayer.Proofs.Topology2.claims
  expLog := TheoryLayer.Proofs.ExpLog.claims
  derivativeUnique := derivativeUnique
  smoothHasDerivative := smoothHasDerivative
  smoothContinuous := smoothContinuous
  linearSmooth := linearSmooth
  compSmooth := compSmooth

/-- The claims of `Calculus` hold. -/
scoped instance assumeCalculus : TheoryLayer.Calculus.Claims := claims

end TheoryLayer.Proofs.Calculus
