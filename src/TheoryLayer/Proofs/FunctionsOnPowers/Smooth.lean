import Mathlib
import TheoryLayer.Books.FunctionsOnPowers
import TheoryLayer.Proofs.FunctionsOnGroups.Linear
import TheoryLayer.Proofs.FunctionsOnPowers.Group

/-!
# Smooth functions on the power `G^V`

Untrusted proof code, a helper of `TheoryLayer.Proofs.FunctionsOnPowers` and
`TheoryLayer.Proofs.ArchimedeanDiscreteSeries`.
For a group of matrices `G` and a set `V`:

* **The classes `Cᵏ` on `G^V` are unique**: for any family `C` with `IsClassesOnPower hG C`, `C k` is the class
  `clsP hG k` defined by recursion (`classesOnPower_iff`), so `IsSmoothOnPower hG f ↔ ∀ m, clsP hG m f`
  (`isSmoothOnPower_iff`). This is `isSmooth_iff` of `FunctionsOnGroups/Linear.lean`, with a direction `(v, X)` in
  place of `X`.
* Each class contains `0` and is closed under sums, complex multiples and left translations `g ↦ f(h g)` (the product
  taken in each place): partial right derivatives are additive, homogeneous and commute with left translation
  (`(h g)` with the entry at `v` replaced by `(h g)_v exp(t X)` is `h` times `g` with `g_v` replaced by
  `g_v exp(t X)`).
* **Slices.** `sliceP f g v ι` is the function `h ↦ (x ↦ f(g')_{ι x})` on `G`, where `g'` is `g` with the entry at
  `v` replaced by `h`. A partial right derivative of `f` in the direction `(v, X)` gives the right derivative of the
  slice in the direction `X` (`isRightDerivative_sliceP`), and the slices of a function of class `Cᵏ` on `G^V` are of
  class `Cᵏ` on `G` (`cls_sliceP`); **the slices of a smooth function on `G^V` are smooth** (`isSmooth_sliceP`).
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnPowers

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (product)
open TheoryLayer.LieAlgebra (lieAlgebra)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove IsRightDerivative IsSmooth)
open TheoryLayer.FunctionsOnPowers (Power replace IsPartialRightDerivative IsContinuousOnPower IsClassesOnPower
  IsSmoothOnPower)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp IsClosedMatrix isContinuousFunction_iff
  hasVectorDerivativeAtZero_iff_forall)
open TheoryLayer.Proofs.FunctionsOnGroups.Linear (lmul rightMove_lmul cls isSmooth_iff)
open scoped TheoryLayer.Proofs.FunctionsOnGroups

set_option linter.unusedSectionVars false

/-! ## Families with one entry replaced -/

section Replace

variable {V A : Type}

theorem replace_self (g : V → A) (v : V) (h : A) : replace g v h v = h := by
  simp [replace]

theorem replace_of_ne (g : V → A) {v w : V} (h : A) (hw : ¬ w = v) : replace g v h w = g w := by
  simp [replace, hw]

theorem replace_replace (g : V → A) (v : V) (h k : A) : replace (replace g v h) v k = replace g v k := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [replace_self, replace_self]
  · rw [replace_of_ne _ _ hw, replace_of_ne _ _ hw, replace_of_ne _ _ hw]

theorem replace_apply_self (g : V → A) (v : V) : replace g v (g v) = g := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [replace_self]
  · rw [replace_of_ne _ _ hw]

/-- A family which agrees with `g` outside `v` and takes the value `h` at `v` is `g` with the entry at `v` replaced
by `h`. -/
theorem eq_replace {g g' : V → A} {v : V} {h : A} (h1 : g' v = h) (h2 : ∀ w, ¬ w = v → g' w = g w) :
    g' = replace g v h := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [replace_self, h1]
  · rw [replace_of_ne _ _ hw, h2 w hw]

end Replace

/-! ## Left translation on the power -/

section Translate

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) {V : Type}

/-- `h g` in `G^V`: the product in each place. -/
def lmulP (h g : Power V G) : Power V G := fun w => lmul hG (h w) (g w)

theorem lmulP_replace (h g : Power V G) (v : V) (k : Elem G) :
    lmulP hG h (replace g v k) = replace (lmulP hG h g) v (lmul hG (h v) k) := by
  funext w
  by_cases hw : w = v
  · subst hw
    simp only [lmulP, replace_self]
  · simp only [lmulP, replace_of_ne _ _ hw]

end Translate

/-! ## Partial right derivatives -/

section Derivative

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type}
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) {V : Type}

/-- **The book's partial right derivative is Mathlib's derivative**, coordinate by coordinate, for finitely many
coordinates. -/
theorem isPartialRightDerivative_iff [Fintype J] (f : Power V G → J → N.C) (v : V) (X : I → I → N.C)
    (hX : lieAlgebra G X) (f' : Power V G → J → N.C) :
    IsPartialRightDerivative hG f v X hX f' ↔ ∀ g a,
      HasDerivAt (fun x : ℝ => complexHom N (f (replace g v (rightMove hG (g v) X hX ((realEquiv N.R).symm x))) a))
        (complexHom N (f' g a)) 0 :=
  forall_congr' fun _ => hasVectorDerivativeAtZero_iff_forall _ _

theorem isPartialRightDerivative_zero [Fintype J] (v : V) (X : I → I → N.C) (hX : lieAlgebra G X) :
    IsPartialRightDerivative hG (fun _ _ => (0 : N.C) : Power V G → J → N.C) v X hX (fun _ _ => 0) := by
  rw [isPartialRightDerivative_iff]
  intro g a
  simp only [map_zero]
  exact hasDerivAt_const _ _

theorem isPartialRightDerivative_add [Fintype J] {f f' d d' : Power V G → J → N.C} {v : V} {X : I → I → N.C}
    {hX : lieAlgebra G X} (h : IsPartialRightDerivative hG f v X hX d)
    (h' : IsPartialRightDerivative hG f' v X hX d') :
    IsPartialRightDerivative hG (fun g a => f g a + f' g a) v X hX (fun g a => d g a + d' g a) := by
  rw [isPartialRightDerivative_iff] at h h' ⊢
  intro g a
  simp only [map_add]
  exact (h g a).add (h' g a)

theorem isPartialRightDerivative_smul [Fintype J] (c : N.C) {f d : Power V G → J → N.C} {v : V}
    {X : I → I → N.C} {hX : lieAlgebra G X} (h : IsPartialRightDerivative hG f v X hX d) :
    IsPartialRightDerivative hG (fun g a => c * f g a) v X hX (fun g a => c * d g a) := by
  rw [isPartialRightDerivative_iff] at h ⊢
  intro g a
  simp only [map_mul]
  exact (h g a).const_mul _

theorem isPartialRightDerivative_lmulP (k : Power V G) {f d : Power V G → J → N.C} {v : V} {X : I → I → N.C}
    {hX : lieAlgebra G X} (h : IsPartialRightDerivative hG f v X hX d) :
    IsPartialRightDerivative hG (fun g => f (lmulP hG k g)) v X hX (fun g => d (lmulP hG k g)) := by
  intro g
  have e : ∀ t, lmulP hG k (replace g v (rightMove hG (g v) X hX t)) =
      replace (lmulP hG k g) v (rightMove hG (lmulP hG k g v) X hX t) := fun t => by
    rw [lmulP_replace]
    congr 1
    exact (rightMove_lmul hG (k v) (g v) X hX t).symm
  have := h (lmulP hG k g)
  simp only [e]
  exact this

end Derivative

/-! ## The classes `Cᵏ` on the power -/

section Classes

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type}
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) {V : Type}

/-- The classes `Cᵏ` on `G^V`, by recursion on `k`. -/
def clsP : ℕ → Subset (Power V G → J → N.C)
  | 0 => fun f => IsContinuousOnPower N f
  | k + 1 => fun f => ∀ (v : V) (X : I → I → N.C) (hX : lieAlgebra G X),
      ∃ f', IsPartialRightDerivative hG f v X hX f' ∧ clsP k f'

/-- The classes `Cᵏ` on `G^V`, indexed by the book's integers. -/
def bookClsP (k : N.Z) : Subset (Power V G → J → N.C) := clsP hG (intEquiv N.Z k).toNat

theorem isClassesOnPower_bookClsP : IsClassesOnPower hG (bookClsP (J := J) (V := V) hG) := by
  constructor
  · intro f
    show clsP hG (intEquiv N.Z Arithmetic.zero).toNat f ↔ _
    rw [show (Arithmetic.zero : N.Z) = 0 from rfl, map_zero]
    rfl
  · intro k hk f
    have hk' : (0 : ℤ) ≤ intEquiv N.Z k := by
      have h0 : intEquiv N.Z (0 : N.Z) ≤ intEquiv N.Z k := (map_le_map_iff (intEquiv N.Z)).2 ((le_def _ _).1 hk)
      rwa [map_zero] at h0
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk'
    show clsP hG (intEquiv N.Z (Arithmetic.add k Arithmetic.one)).toNat f ↔ _
    rw [show Arithmetic.add k Arithmetic.one = k + 1 from rfl, map_add, map_one, hm]
    show clsP hG (m + 1) f ↔ _
    unfold bookClsP
    rw [hm]
    rfl

/-- **The classes `Cᵏ` on `G^V` are unique**: any family with `IsClassesOnPower` is `clsP`. -/
theorem classesOnPower_iff {C : N.Z → Subset (Power V G → J → N.C)} (hC : IsClassesOnPower hG C) :
    ∀ (m : ℕ) (f : Power V G → J → N.C), C ((intEquiv N.Z).symm m) f ↔ clsP hG m f
  | 0, f => by
    rw [Nat.cast_zero, map_zero]
    exact hC.1 f
  | m + 1, f => by
    have h0 : (0 : N.Z) ≤ (intEquiv N.Z).symm m := by
      have := (map_le_map_iff (intEquiv N.Z).symm).2 (Int.natCast_nonneg m)
      rwa [map_zero] at this
    rw [Nat.cast_succ, map_add, map_one]
    refine ((hC.2 _ ((le_def _ _).2 h0) f)).trans ?_
    exact forall_congr' fun v => forall_congr' fun X => forall_congr' fun hX => exists_congr fun f' =>
      and_congr_right' (classesOnPower_iff hC m f')

/-- **Smoothness on `G^V` is membership in every class `clsP m`.** -/
theorem isSmoothOnPower_iff (f : Power V G → J → N.C) : IsSmoothOnPower hG f ↔ ∀ m, clsP hG m f := by
  constructor
  · intro hf m
    have h0 : (0 : N.Z) ≤ (intEquiv N.Z).symm m := by
      have := (map_le_map_iff (intEquiv N.Z).symm).2 (Int.natCast_nonneg m)
      rwa [map_zero] at this
    obtain ⟨C, hC, hfC⟩ := hf _ ((le_def _ _).2 h0)
    exact (classesOnPower_iff hG hC m f).1 hfC
  · intro hf k _
    exact ⟨bookClsP hG, isClassesOnPower_bookClsP hG, hf _⟩

variable (hc : IsClosedMatrix G)
include hc

theorem clsP_zero [Fintype J] : ∀ m, clsP hG m (fun _ _ => (0 : N.C) : Power V G → J → N.C)
  | 0 => (isContinuousOnPower_iff hG hc V _).2 fun j => by simpa using continuous_const
  | m + 1 => fun v X hX => ⟨_, isPartialRightDerivative_zero hG v X hX, clsP_zero m⟩

theorem clsP_add [Fintype J] : ∀ (m : ℕ) {f f' : Power V G → J → N.C}, clsP hG m f → clsP hG m f' →
    clsP hG m (fun g a => f g a + f' g a)
  | 0, f, f', h, h' => (isContinuousOnPower_iff hG hc V _).2 fun j => by
      simp only [map_add]
      exact ((isContinuousOnPower_iff hG hc V _).1 h j).add ((isContinuousOnPower_iff hG hc V _).1 h' j)
  | m + 1, f, f', h, h' => fun v X hX => by
      obtain ⟨d, hd, hdm⟩ := h v X hX
      obtain ⟨d', hd', hdm'⟩ := h' v X hX
      exact ⟨_, isPartialRightDerivative_add hG hd hd', clsP_add m hdm hdm'⟩

theorem clsP_smul [Fintype J] (c : N.C) : ∀ (m : ℕ) {f : Power V G → J → N.C}, clsP hG m f →
    clsP hG m (fun g a => c * f g a)
  | 0, f, h => (isContinuousOnPower_iff hG hc V _).2 fun j => by
      simp only [map_mul]
      exact continuous_const.mul ((isContinuousOnPower_iff hG hc V _).1 h j)
  | m + 1, f, h => fun v X hX => by
      obtain ⟨d, hd, hdm⟩ := h v X hX
      exact ⟨_, isPartialRightDerivative_smul hG c hd, clsP_smul c m hdm⟩

theorem clsP_lmulP (k : Power V G) : ∀ (m : ℕ) {f : Power V G → J → N.C}, clsP hG m f →
    clsP hG m (fun g => f (lmulP hG k g))
  | 0, f, h => (isContinuousOnPower_iff hG hc V _).2 fun j => by
      let k' : PGrp hG hc V := k
      exact ((isContinuousOnPower_iff hG hc V _).1 h j).comp
        (continuous_const.mul continuous_id : Continuous fun g : PGrp hG hc V => k' * g)
  | m + 1, f, h => fun v X hX => by
      obtain ⟨d, hd, hdm⟩ := h v X hX
      exact ⟨_, isPartialRightDerivative_lmulP hG k hd, clsP_lmulP k m hdm⟩

theorem isSmoothOnPower_zero [Fintype J] : IsSmoothOnPower hG (fun _ _ => (0 : N.C) : Power V G → J → N.C) :=
  (isSmoothOnPower_iff hG _).2 (clsP_zero hG hc)

theorem isSmoothOnPower_add [Fintype J] {f f' : Power V G → J → N.C} (h : IsSmoothOnPower hG f)
    (h' : IsSmoothOnPower hG f') : IsSmoothOnPower hG (fun g a => f g a + f' g a) :=
  (isSmoothOnPower_iff hG _).2 fun m =>
    clsP_add hG hc m ((isSmoothOnPower_iff hG _).1 h m) ((isSmoothOnPower_iff hG _).1 h' m)

theorem isSmoothOnPower_smul [Fintype J] (c : N.C) {f : Power V G → J → N.C} (h : IsSmoothOnPower hG f) :
    IsSmoothOnPower hG (fun g a => c * f g a) :=
  (isSmoothOnPower_iff hG _).2 fun m => clsP_smul hG hc c m ((isSmoothOnPower_iff hG _).1 h m)

theorem isSmoothOnPower_lmulP (k : Power V G) {f : Power V G → J → N.C} (h : IsSmoothOnPower hG f) :
    IsSmoothOnPower hG (fun g => f (lmulP hG k g)) :=
  (isSmoothOnPower_iff hG _).2 fun m => clsP_lmulP hG hc k m ((isSmoothOnPower_iff hG _).1 h m)

end Classes

/-! ## Slices -/

section Slices

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type}
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) {V : Type} {K : Type}

/-- **The slice of `f` at `g` in the place `v`, along the coordinates `ι`**: `h ↦ (x ↦ f(g')_{ι x})`, where `g'` is
`g` with the entry at `v` replaced by `h`. -/
def sliceP (f : Power V G → J → N.C) (g : Power V G) (v : V) (ι : K → J) : Elem G → K → N.C :=
  fun h x => f (replace g v h) (ι x)

/-- **A partial right derivative gives the right derivative of the slices.** -/
theorem isRightDerivative_sliceP {f d : Power V G → J → N.C} {v : V} {X : I → I → N.C} {hX : lieAlgebra G X}
    (hd : IsPartialRightDerivative hG f v X hX d) (g : Power V G) (ι : K → J) :
    IsRightDerivative hG (sliceP f g v ι) X hX (sliceP d g v ι) := by
  intro h ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hd (replace g v h) ε hε
  refine ⟨δ, hδ, fun t ht x => ?_⟩
  have := hδ' t ht (ι x)
  simp only [replace_self, replace_replace] at this
  exact this

theorem continuous_replace (hc : IsClosedMatrix G) (g : PGrp hG hc V) (v : V) :
    Continuous fun k : Grp hG hc => (replace g v k : PGrp hG hc V) := by
  refine continuous_pi fun w => ?_
  by_cases hw : w = v
  · subst hw
    simp only [replace_self]
    exact continuous_id
  · simp only [replace_of_ne _ _ hw]
    exact continuous_const

variable (hc : IsClosedMatrix G)
include hc

/-- **The slices of a function of class `Cᵏ` on `G^V` are of class `Cᵏ` on `G`.** -/
theorem cls_sliceP (ι : K → J) : ∀ (m : ℕ) {f : Power V G → J → N.C}, clsP hG m f → ∀ g v,
    cls hG m (sliceP f g v ι)
  | 0, f, h, g, v => (isContinuousFunction_iff hG hc _).2 fun x =>
      ((isContinuousOnPower_iff hG hc V f).1 h (ι x)).comp (continuous_replace hG hc (g : PGrp hG hc V) v)
  | m + 1, f, h, g, v => fun X hX => by
      obtain ⟨d, hd, hdm⟩ := h v X hX
      exact ⟨_, isRightDerivative_sliceP hG hd g ι, cls_sliceP ι m hdm g v⟩

/-- **The slices of a smooth function on `G^V` are smooth.** -/
theorem isSmooth_sliceP {f : Power V G → J → N.C} (hf : IsSmoothOnPower hG f) (g : Power V G) (v : V)
    (ι : K → J) : IsSmooth hG (sliceP f g v ι) :=
  (isSmooth_iff hG _).2 fun m => cls_sliceP hG hc ι m ((isSmoothOnPower_iff hG f).1 hf m) g v

end Slices

end TheoryLayer.Proofs.FunctionsOnPowers
