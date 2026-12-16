import Mathlib
import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Proofs.FunctionsOnGroups.Derivative
import TheoryLayer.Proofs.FunctionsOnGroups.Haar
import TheoryLayer.Proofs.FunctionsOnGroups.HaarUnique

/-!
# Linear operations and left translations of functions on a closed group of matrices

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Solutions`. For a group of matrices `G`:

* **Smoothness.** The classes `Cᵏ` of the book are unique: for any family `C` with `IsClasses hG C`, `C k` is the class
  `cls hG k` defined by recursion (`classes_iff`). So `IsSmooth hG f ↔ ∀ m, cls hG m f` (`isSmooth_iff`). Each class
  contains `0` and is closed under sums, complex multiples and left translations `g ↦ f(h g)`: right derivatives are
  additive, homogeneous and commute with left translation (`(h g) exp(t X) = h (g exp(t X))`).
* **The complexified right derivative** (`complexRightDerivative`) is additive, homogeneous and commutes with left
  translation, by uniqueness (`crd_eq`).
* **Square integrability.** `IsSquareIntegrable f` is continuity together with a bound of `∫ ψ` for the Haar measure
  `haarG`, for continuous `ψ` with compact support between `0` and `|f_j|²` (`isSquareIntegrable_iff`, via
  `exists_eq_mul_haar`: a Haar integral of the book is a positive multiple of `∫ · d haarG`). The bound (`Bdd`) is
  preserved by sums (`ψ = min(ψ, w) + (ψ − min(ψ, w))`), by positive multiples and by left translation.
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnGroups.Linear

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove IsRightDerivative IsSmooth IsClasses
  IsContinuousFunction IsComplexRightDerivative IsRealForm complexRightDerivative IsSquareIntegrable TestFunction
  IsHaarIntegral HasVectorDerivativeAtZero)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_injective toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (realEquiv_normSq)
open TheoryLayer.Proofs.FunctionsOnGroups (isRightDerivative_iff isContinuousFunction_iff Grp IsClosedMatrix
  haarG rf exists_eq_mul_haar isTestFunction_of continuous_testFunction hasCompactSupport_testFunction haarIntegral
  isHaarIntegral realEquiv_haarIntegral)
open MeasureTheory

set_option linter.unusedSectionVars false

/-! ## Left translation -/

section Translate

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G)

/-- `h g`, as an element of `G`. -/
def lmul (h g : Elem G) : Elem G := ⟨product h.val g.val, hG.mul_mem _ _ h.mem g.mem⟩

/-- The book's product of square matrices is associative. -/
theorem product_assoc (A B C : I → I → N.C) : product (product A B) C = product A (product B C) := by
  classical
  have := finite_of_finite I
  let _ := Fintype.ofFinite I
  apply toMatrix_injective N
  rw [toMatrix_product, toMatrix_product, toMatrix_product, toMatrix_product, Matrix.mul_assoc]

/-- `(h g) exp(t X) = h (g exp(t X))`. -/
theorem rightMove_lmul (h g : Elem G) (X : I → I → N.C) (hX : lieAlgebra G X) (t : N.R) :
    rightMove hG (lmul hG h g) X hX t = lmul hG h (rightMove hG g X hX t) :=
  TheoryLayer.Proofs.Fields.Elem.ext' (product_assoc _ _ _)

end Translate

/-! ## Right derivatives -/

section Derivative

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type} {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G)

theorem isRightDerivative_zero (X : I → I → N.C) (hX : lieAlgebra G X) [Fintype J] :
    IsRightDerivative hG (fun _ _ => (0 : N.C) : Elem G → J → N.C) X hX (fun _ _ => 0) := by
  rw [isRightDerivative_iff]
  intro g a
  simp only [map_zero]
  exact hasDerivAt_const _ _

theorem isRightDerivative_add [Fintype J] {f f' d d' : Elem G → J → N.C} {X : I → I → N.C} {hX : lieAlgebra G X}
    (h : IsRightDerivative hG f X hX d) (h' : IsRightDerivative hG f' X hX d') :
    IsRightDerivative hG (fun g a => f g a + f' g a) X hX (fun g a => d g a + d' g a) := by
  rw [isRightDerivative_iff] at h h' ⊢
  intro g a
  simp only [map_add]
  exact (h g a).add (h' g a)

theorem isRightDerivative_smul [Fintype J] (c : N.C) {f d : Elem G → J → N.C} {X : I → I → N.C}
    {hX : lieAlgebra G X} (h : IsRightDerivative hG f X hX d) :
    IsRightDerivative hG (fun g a => c * f g a) X hX (fun g a => c * d g a) := by
  rw [isRightDerivative_iff] at h ⊢
  intro g a
  simp only [map_mul]
  exact (h g a).const_mul _

theorem isRightDerivative_lmul (k : Elem G) {f d : Elem G → J → N.C} {X : I → I → N.C} {hX : lieAlgebra G X}
    (h : IsRightDerivative hG f X hX d) :
    IsRightDerivative hG (fun g => f (lmul hG k g)) X hX (fun g => d (lmul hG k g)) := by
  intro g
  have := h (lmul hG k g)
  simp only [rightMove_lmul] at this
  exact this

end Derivative

/-! ## The classes `Cᵏ` -/

section Classes

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type} {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G)

/-- The classes `Cᵏ` of the book, by recursion on `k`. -/
def cls : ℕ → Subset (Elem G → J → N.C)
  | 0 => fun f => IsContinuousFunction N f
  | k + 1 => fun f => ∀ (X : I → I → N.C) (hX : lieAlgebra G X), ∃ f', IsRightDerivative hG f X hX f' ∧ cls k f'

/-- The classes `Cᵏ`, indexed by the book's integers. -/
def bookCls (k : N.Z) : Subset (Elem G → J → N.C) := cls hG (intEquiv N.Z k).toNat

theorem isClasses_bookCls : IsClasses hG (bookCls (J := J) hG) := by
  constructor
  · intro f
    show cls hG (intEquiv N.Z Arithmetic.zero).toNat f ↔ _
    rw [show (Arithmetic.zero : N.Z) = 0 from rfl, map_zero]
    rfl
  · intro k hk f
    have hk' : (0 : ℤ) ≤ intEquiv N.Z k := by
      have h0 : intEquiv N.Z (0 : N.Z) ≤ intEquiv N.Z k := (map_le_map_iff (intEquiv N.Z)).2 ((le_def _ _).1 hk)
      rwa [map_zero] at h0
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk'
    show cls hG (intEquiv N.Z (Arithmetic.add k Arithmetic.one)).toNat f ↔ _
    rw [show Arithmetic.add k Arithmetic.one = k + 1 from rfl, map_add, map_one, hm]
    show cls hG (m + 1) f ↔ _
    unfold bookCls
    rw [hm]
    rfl

/-- **The classes `Cᵏ` are unique**: any family with `IsClasses` is `cls`. -/
theorem classes_iff {C : N.Z → Subset (Elem G → J → N.C)} (hC : IsClasses hG C) :
    ∀ (m : ℕ) (f : Elem G → J → N.C), C ((intEquiv N.Z).symm m) f ↔ cls hG m f
  | 0, f => by
    rw [Nat.cast_zero, map_zero]
    exact hC.1 f
  | m + 1, f => by
    have h0 : (0 : N.Z) ≤ (intEquiv N.Z).symm m := by
      have := (map_le_map_iff (intEquiv N.Z).symm).2 (Int.natCast_nonneg m)
      rwa [map_zero] at this
    rw [Nat.cast_succ, map_add, map_one]
    refine ((hC.2 _ ((le_def _ _).2 h0) f)).trans ?_
    exact forall_congr' fun X => forall_congr' fun hX => exists_congr fun f' =>
      and_congr_right' (classes_iff hC m f')

/-- **Smoothness is membership in every class `cls m`.** -/
theorem isSmooth_iff (f : Elem G → J → N.C) : IsSmooth hG f ↔ ∀ m, cls hG m f := by
  constructor
  · intro hf m
    have h0 : (0 : N.Z) ≤ (intEquiv N.Z).symm m := by
      have := (map_le_map_iff (intEquiv N.Z).symm).2 (Int.natCast_nonneg m)
      rwa [map_zero] at this
    obtain ⟨C, hC, hfC⟩ := hf _ ((le_def _ _).2 h0)
    exact (classes_iff hG hC m f).1 hfC
  · intro hf k _
    exact ⟨bookCls hG, isClasses_bookCls hG, hf _⟩

variable (hc : IsClosedMatrix G)
include hc

theorem cls_zero [Fintype J] : ∀ m, cls hG m (fun _ _ => (0 : N.C) : Elem G → J → N.C)
  | 0 => (isContinuousFunction_iff hG hc _).2 fun j => by simpa using continuous_const
  | m + 1 => fun X hX => ⟨_, isRightDerivative_zero hG X hX, cls_zero m⟩

theorem cls_add [Fintype J] : ∀ (m : ℕ) {f f' : Elem G → J → N.C}, cls hG m f → cls hG m f' →
    cls hG m (fun g a => f g a + f' g a)
  | 0, f, f', h, h' => (isContinuousFunction_iff hG hc _).2 fun j => by
      simp only [map_add]
      exact ((isContinuousFunction_iff hG hc _).1 h j).add ((isContinuousFunction_iff hG hc _).1 h' j)
  | m + 1, f, f', h, h' => fun X hX => by
      obtain ⟨d, hd, hdm⟩ := h X hX
      obtain ⟨d', hd', hdm'⟩ := h' X hX
      exact ⟨_, isRightDerivative_add hG hd hd', cls_add m hdm hdm'⟩

theorem cls_smul [Fintype J] (c : N.C) : ∀ (m : ℕ) {f : Elem G → J → N.C}, cls hG m f →
    cls hG m (fun g a => c * f g a)
  | 0, f, h => (isContinuousFunction_iff hG hc _).2 fun j => by
      simp only [map_mul]
      exact continuous_const.mul ((isContinuousFunction_iff hG hc _).1 h j)
  | m + 1, f, h => fun X hX => by
      obtain ⟨d, hd, hdm⟩ := h X hX
      exact ⟨_, isRightDerivative_smul hG c hd, cls_smul c m hdm⟩

theorem cls_lmul (k : Elem G) : ∀ (m : ℕ) {f : Elem G → J → N.C}, cls hG m f →
    cls hG m (fun g => f (lmul hG k g))
  | 0, f, h => (isContinuousFunction_iff hG hc _).2 fun j => by
      let k' : Grp hG hc := k
      exact ((isContinuousFunction_iff hG hc _).1 h j).comp (continuous_const.mul continuous_id : Continuous fun g : Grp hG hc => k' * g)
  | m + 1, f, h => fun X hX => by
      obtain ⟨d, hd, hdm⟩ := h X hX
      exact ⟨_, isRightDerivative_lmul hG k hd, cls_lmul k m hdm⟩

theorem isSmooth_zero [Fintype J] : IsSmooth hG (fun _ _ => (0 : N.C) : Elem G → J → N.C) :=
  (isSmooth_iff hG _).2 (cls_zero hG hc)

theorem isSmooth_add [Fintype J] {f f' : Elem G → J → N.C} (h : IsSmooth hG f) (h' : IsSmooth hG f') :
    IsSmooth hG (fun g a => f g a + f' g a) :=
  (isSmooth_iff hG _).2 fun m => cls_add hG hc m ((isSmooth_iff hG _).1 h m) ((isSmooth_iff hG _).1 h' m)

theorem isSmooth_smul [Fintype J] (c : N.C) {f : Elem G → J → N.C} (h : IsSmooth hG f) :
    IsSmooth hG (fun g a => c * f g a) :=
  (isSmooth_iff hG _).2 fun m => cls_smul hG hc c m ((isSmooth_iff hG _).1 h m)

theorem isSmooth_lmul (k : Elem G) {f : Elem G → J → N.C} (h : IsSmooth hG f) :
    IsSmooth hG (fun g => f (lmul hG k g)) :=
  (isSmooth_iff hG _).2 fun m => cls_lmul hG hc k m ((isSmooth_iff hG _).1 h m)

end Classes

/-! ## The complexified right derivative -/

section Complex

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type}
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) (hc : TheoryLayer.FunctionsOnGroups.IsClosedSet G)
  (hR : IsRealForm G)

/-- **The complexified right derivative at `Z = A + i B` is `R_A f + i R_B f`.** -/
theorem crd_eq {f : Elem G → J → N.C} (hf : IsSmooth hG f) {Z A B : I → I → N.C} (hA : lieAlgebra G A)
    (hB : lieAlgebra G B) (hZ : Z = add A (smul (imag N) B)) {FA FB : Elem G → J → N.C}
    (h1 : IsRightDerivative hG f A hA FA) (h2 : IsRightDerivative hG f B hB FB) :
    complexRightDerivative hG hc hR f hf Z = fun g a => FA g a + imag N * FB g a := by
  unfold complexRightDerivative
  symm
  exact TheoryLayer.Proofs.Logic.eq_the _ _ ⟨A, hA, B, hB, FA, FB, hZ, h1, h2, rfl⟩

theorem exists_isRightDerivative {f : Elem G → J → N.C} (hf : IsSmooth hG f) (X : I → I → N.C)
    (hX : lieAlgebra G X) : ∃ d, IsRightDerivative hG f X hX d := by
  obtain ⟨d, hd, -⟩ := (isSmooth_iff hG f).1 hf 1 X hX
  exact ⟨d, hd⟩

theorem crd_zero [Fintype J] (hf : IsSmooth hG (fun _ _ => (0 : N.C) : Elem G → J → N.C)) (Z : I → I → N.C) :
    complexRightDerivative hG hc hR (fun _ _ => (0 : N.C) : Elem G → J → N.C) hf Z = fun _ _ => 0 := by
  obtain ⟨A, B, hA, hB, hZ⟩ := hR.1 Z
  rw [crd_eq hG hc hR hf hA hB hZ (isRightDerivative_zero hG A hA) (isRightDerivative_zero hG B hB)]
  funext g a
  ring

theorem crd_add [Fintype J] {f f' : Elem G → J → N.C} (hf : IsSmooth hG f) (hf' : IsSmooth hG f')
    (hf'' : IsSmooth hG (fun g a => f g a + f' g a)) (Z : I → I → N.C) :
    complexRightDerivative hG hc hR (fun g a => f g a + f' g a) hf'' Z =
      fun g a => complexRightDerivative hG hc hR f hf Z g a + complexRightDerivative hG hc hR f' hf' Z g a := by
  obtain ⟨A, B, hA, hB, hZ⟩ := hR.1 Z
  obtain ⟨FA, hFA⟩ := exists_isRightDerivative hG hf A hA
  obtain ⟨FB, hFB⟩ := exists_isRightDerivative hG hf B hB
  obtain ⟨FA', hFA'⟩ := exists_isRightDerivative hG hf' A hA
  obtain ⟨FB', hFB'⟩ := exists_isRightDerivative hG hf' B hB
  rw [crd_eq hG hc hR hf'' hA hB hZ (isRightDerivative_add hG hFA hFA') (isRightDerivative_add hG hFB hFB'),
    crd_eq hG hc hR hf hA hB hZ hFA hFB, crd_eq hG hc hR hf' hA hB hZ hFA' hFB']
  funext g a
  ring

theorem crd_smul [Fintype J] (c : N.C) {f : Elem G → J → N.C} (hf : IsSmooth hG f)
    (hf' : IsSmooth hG (fun g a => c * f g a)) (Z : I → I → N.C) :
    complexRightDerivative hG hc hR (fun g a => c * f g a) hf' Z =
      fun g a => c * complexRightDerivative hG hc hR f hf Z g a := by
  obtain ⟨A, B, hA, hB, hZ⟩ := hR.1 Z
  obtain ⟨FA, hFA⟩ := exists_isRightDerivative hG hf A hA
  obtain ⟨FB, hFB⟩ := exists_isRightDerivative hG hf B hB
  rw [crd_eq hG hc hR hf' hA hB hZ (isRightDerivative_smul hG c hFA) (isRightDerivative_smul hG c hFB),
    crd_eq hG hc hR hf hA hB hZ hFA hFB]
  funext g a
  ring

theorem crd_lmul (k : Elem G) {f : Elem G → J → N.C} (hf : IsSmooth hG f)
    (hf' : IsSmooth hG (fun g => f (lmul hG k g))) (Z : I → I → N.C) :
    complexRightDerivative hG hc hR (fun g => f (lmul hG k g)) hf' Z =
      fun g => complexRightDerivative hG hc hR f hf Z (lmul hG k g) := by
  obtain ⟨A, B, hA, hB, hZ⟩ := hR.1 Z
  obtain ⟨FA, hFA⟩ := exists_isRightDerivative hG hf A hA
  obtain ⟨FB, hFB⟩ := exists_isRightDerivative hG hf B hB
  rw [crd_eq hG hc hR hf' hA hB hZ (isRightDerivative_lmul hG k hFA) (isRightDerivative_lmul hG k hFB),
    crd_eq hG hc hR hf hA hB hZ hFA hFB]

end Complex

/-! ## Square integrability -/

section Square

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type} {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

/-- **`w` has bounded integrals from below**: the integrals `∫ ψ` for the Haar measure, over continuous `ψ` with
compact support and `0 ≤ ψ ≤ w`, are bounded above. -/
def Bdd (w : Grp hG hc → ℝ) : Prop :=
  ∃ M : ℝ, ∀ ψ : Grp hG hc → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ g, 0 ≤ ψ g ∧ ψ g ≤ w g) →
    ∫ g, ψ g ∂haarG hG hc ≤ M

theorem bdd_mono {w w' : Grp hG hc → ℝ} (hle : ∀ g, w g ≤ w' g) (h : Bdd hG hc w') : Bdd hG hc w := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun ψ hψc hψs hψ => hM ψ hψc hψs fun g => ⟨(hψ g).1, (hψ g).2.trans (hle g)⟩⟩

theorem bdd_zero : Bdd hG hc (fun _ => 0) := by
  refine ⟨0, fun ψ _ _ hψ => ?_⟩
  have : ψ = fun _ => 0 := funext fun g => le_antisymm (hψ g).2 (hψ g).1
  subst this
  simp

theorem bdd_smul {w : Grp hG hc → ℝ} (c : ℝ) (hc0 : 0 ≤ c) (h : Bdd hG hc w) :
    Bdd hG hc (fun g => c * w g) := by
  rcases hc0.eq_or_lt with rfl | hpos
  · exact bdd_mono hG hc (fun g => by simp) (bdd_zero hG hc)
  obtain ⟨M, hM⟩ := h
  refine ⟨c * M, fun ψ hψc hψs hψ => ?_⟩
  have h1 := hM (fun g => c⁻¹ * ψ g) (continuous_const.mul hψc) (hψs.mul_left)
    (fun g => ⟨mul_nonneg (inv_nonneg.2 hpos.le) (hψ g).1, (inv_mul_le_iff₀ hpos).2 (hψ g).2⟩)
  rw [integral_const_mul] at h1
  calc ∫ g, ψ g ∂haarG hG hc = c * (c⁻¹ * ∫ g, ψ g ∂haarG hG hc) := by field_simp
    _ ≤ c * M := mul_le_mul_of_nonneg_left h1 hpos.le

theorem bdd_add {w w' : Grp hG hc → ℝ} (hw : Continuous w) (hw0 : ∀ g, 0 ≤ w g) (hw'0 : ∀ g, 0 ≤ w' g)
    (h : Bdd hG hc w) (h' : Bdd hG hc w') : Bdd hG hc (fun g => w g + w' g) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨M', hM'⟩ := h'
  refine ⟨M + M', fun ψ hψc hψs hψ => ?_⟩
  set ψ1 : Grp hG hc → ℝ := fun g => min (ψ g) (w g) with hψ1
  have h1c : Continuous ψ1 := hψc.min hw
  have h1s : HasCompactSupport ψ1 := by
    refine hψs.mono fun g hg h0 => hg ?_
    simp only [hψ1, h0]
    exact min_eq_left (hw0 g)
  have h2c : Continuous (fun g => ψ g - ψ1 g) := hψc.sub h1c
  have h2s : HasCompactSupport (fun g => ψ g - ψ1 g) := hψs.sub h1s
  have e : ∫ g, ψ g ∂haarG hG hc = ∫ g, ψ1 g ∂haarG hG hc + ∫ g, (ψ g - ψ1 g) ∂haarG hG hc := by
    rw [← integral_add (h1c.integrable_of_hasCompactSupport h1s) (h2c.integrable_of_hasCompactSupport h2s)]
    congr 1
    funext g
    ring
  have b1 := hM ψ1 h1c h1s fun g => ⟨le_min (hψ g).1 (hw0 g), min_le_right _ _⟩
  have b2 := hM' _ h2c h2s fun g => by
    refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
    rcases le_total (ψ g) (w g) with hle | hle
    · simp only [hψ1, min_eq_left hle, sub_self]
      exact hw'0 g
    · simp only [hψ1, min_eq_right hle]
      linarith [(hψ g).2]
  linarith

theorem bdd_translate {w : Grp hG hc → ℝ} (k : Grp hG hc) (h : Bdd hG hc w) :
    Bdd hG hc (fun g => w (k * g)) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun ψ hψc hψs hψ => ?_⟩
  have h1 := hM (fun g => ψ (k⁻¹ * g)) (hψc.comp (continuous_const.mul continuous_id))
    (hψs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)) fun g => by
      refine ⟨(hψ _).1, ?_⟩
      have := (hψ (k⁻¹ * g)).2
      simp only [mul_inv_cancel_left] at this
      exact this
  rwa [integral_mul_left_eq_self (fun g => ψ g) k⁻¹] at h1

/-- **Square integrability, with Mathlib's Haar measure**: continuity and `Bdd` of every `|f_j|²`. -/
theorem isSquareIntegrable_iff (f : Elem G → J → N.C) :
    IsSquareIntegrable f ↔ IsContinuousFunction N f ∧
      ∀ j, Bdd hG hc (fun g => Complex.normSq (complexHom N (f g j))) := by
  constructor
  · rintro ⟨hfc, H, hH, hb⟩
    refine ⟨hfc, fun j => ?_⟩
    obtain ⟨M, hM⟩ := hb j
    obtain ⟨a, ha, hHa⟩ := exists_eq_mul_haar hG hc hH
    refine ⟨realEquiv N.R M / a, fun ψ hψc hψs hψ => ?_⟩
    let φ : TestFunction N G := ⟨_, isTestFunction_of hG hc ψ hψc hψs⟩
    have key : ∀ x y : N.R, realEquiv N.R x ≤ realEquiv N.R y →
        (TheoryLayer.Numbers.Order.lt x y ∨ x = y) := fun x y h => (le_def _ _).2 ((map_le_map_iff _).1 h)
    have hφ := hM φ fun g => ⟨key _ _ (by
        show realEquiv N.R 0 ≤ realEquiv N.R ((realEquiv N.R).symm (ψ g))
        rw [map_zero, OrderRingIso.apply_symm_apply]
        exact (hψ g).1), key _ _ (by
        show realEquiv N.R ((realEquiv N.R).symm (ψ g)) ≤ _
        rw [realEquiv_normSq, OrderRingIso.apply_symm_apply]
        exact (hψ g).2)⟩
    have h1 := (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 hφ)
    rw [hHa] at h1
    have e : ∫ g, rf hG hc φ.val g ∂haarG hG hc = ∫ g, ψ g ∂haarG hG hc := by
      congr 1
      funext g
      exact OrderRingIso.apply_symm_apply (realEquiv N.R) (ψ g)
    rw [e] at h1
    rw [le_div_iff₀ ha]
    linarith
  · rintro ⟨hfc, hb⟩
    refine ⟨hfc, haarIntegral hG hc, isHaarIntegral hG hc, fun j => ?_⟩
    obtain ⟨M, hM⟩ := hb j
    refine ⟨(realEquiv N.R).symm M, fun φ hφ => ?_⟩
    have h1 := hM (rf hG hc φ.val) (continuous_testFunction hG hc φ) (hasCompactSupport_testFunction hG hc φ)
      fun g => ⟨by
        have := (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 (hφ g).1)
        rw [show (realEquiv N.R) Arithmetic.zero = 0 from map_zero _] at this
        exact this, by
        beta_reduce
        rw [rf, ← realEquiv_normSq]
        exact (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 (hφ g).2)⟩
    refine (le_def _ _).1 ?_
    refine (map_le_map_iff (realEquiv N.R)).1 ?_
    rw [realEquiv_haarIntegral, OrderRingIso.apply_symm_apply]
    exact h1

theorem normSq_add_le (a b : ℂ) : Complex.normSq (a + b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have := norm_add_le a b
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

theorem continuous_normSq {f : Elem G → J → N.C} (hf : IsContinuousFunction N f) (j : J) :
    Continuous (fun g : Grp hG hc => Complex.normSq (complexHom N (f g j))) :=
  Complex.continuous_normSq.comp ((isContinuousFunction_iff hG hc f).1 hf j)

include hG hc in
theorem isSquareIntegrable_zero [Fintype J] :
    IsSquareIntegrable (fun _ _ => (0 : N.C) : Elem G → J → N.C) := by
  refine (isSquareIntegrable_iff hG hc _).2 ⟨cls_zero hG hc 0, fun j => ?_⟩
  exact bdd_mono hG hc (fun g => by simp) (bdd_zero hG hc)

include hG hc in
theorem isSquareIntegrable_add [Fintype J] {f f' : Elem G → J → N.C} (h : IsSquareIntegrable f)
    (h' : IsSquareIntegrable f') : IsSquareIntegrable (fun g a => f g a + f' g a) := by
  rw [isSquareIntegrable_iff hG hc] at h h' ⊢
  refine ⟨cls_add hG hc 0 h.1 h'.1, fun j => ?_⟩
  refine bdd_mono hG hc (fun g => ?_) (bdd_add hG hc ((continuous_normSq hG hc h.1 j).const_smul (2 : ℝ))
    (fun g => mul_nonneg zero_le_two (Complex.normSq_nonneg _))
    (fun g => mul_nonneg zero_le_two (Complex.normSq_nonneg _))
    (bdd_smul hG hc 2 zero_le_two (h.2 j)) (bdd_smul hG hc 2 zero_le_two (h'.2 j)))
  simp only [map_add]
  exact normSq_add_le _ _

include hG hc in
theorem isSquareIntegrable_smul [Fintype J] (c : N.C) {f : Elem G → J → N.C} (h : IsSquareIntegrable f) :
    IsSquareIntegrable (fun g a => c * f g a) := by
  rw [isSquareIntegrable_iff hG hc] at h ⊢
  refine ⟨cls_smul hG hc c 0 h.1, fun j => ?_⟩
  refine bdd_mono hG hc (fun g => ?_) (bdd_smul hG hc _ (Complex.normSq_nonneg (complexHom N c)) (h.2 j))
  simp only [map_mul, le_refl]

include hc in
theorem isSquareIntegrable_lmul (k : Elem G) {f : Elem G → J → N.C} (h : IsSquareIntegrable f) :
    IsSquareIntegrable (fun g => f (lmul hG k g)) := by
  rw [isSquareIntegrable_iff hG hc] at h ⊢
  exact ⟨cls_lmul hG hc k 0 h.1, fun j => bdd_translate hG hc (k : Grp hG hc) (h.2 j)⟩

end Square

end TheoryLayer.Proofs.FunctionsOnGroups.Linear
