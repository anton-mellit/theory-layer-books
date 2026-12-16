import Mathlib
import TheoryLayer.Proofs.FunctionsOnGroups
import TheoryLayer.Proofs.FunctionsOnGroups.Linear
import TheoryLayer.Proofs.FunctionsOnGroups.RightCalculus

/-!
# The commutator of right derivatives on a closed group of matrices

Untrusted proof code. Let `G` be a closed group of matrices and `f` a smooth function on `G` with values in `ℂᴶ`, in
the sense of the book `TheoryLayer.Books.FunctionsOnGroups`: `f` is continuous and all its iterated right derivatives
`R_X f(g) = d/dt f(g exp(t X))` at `t = 0`, for `X` in the Lie algebra of `G`, exist and are continuous. The analysis
is in the helper `RightCalculus.lean` (Mathlib only); this file carries it to the book.

* **Smooth functions.** The right derivative of a smooth function exists and is smooth
  (`exists_isRightDerivative_isSmooth`, `isSmooth_of_isRightDerivative`); on a real form its complexified right
  derivative `R_Z f = R_A f + i R_B f`, `Z = A + i B`, exists (`exists_isComplexRightDerivative`) and is smooth
  (`isSmooth_of_isComplexRightDerivative`).
* **Transport.** `matSet` is the set of the matrices of Mathlib of the elements of `G`, a closed monoid whose Lie
  algebra is the book's (`lieAlgebra_iff`); `sc f a` is the coordinate `a` of `f` as a function of matrices. A smooth
  `f` gives functions of class `C²` (`isC2_sc`), and the book's right derivatives are those of the helper
  (`hasRDeriv_sc`).
* **The Lie algebra** of a closed group of matrices is closed under commutators (`lieAlgebra_bracket_mem`).
* **Linearity in the direction**: `R_{X + Y} f = R_X f + R_Y f` and `R_{−X} f = −R_X f`
  (`rightDerivative_add_dir`, `rightDerivative_neg_dir`).
* **The commutator, real directions** (`rightDerivative_bracket`): `R_X R_Y f − R_Y R_X f = R_{[X, Y]} f` for `X`, `Y`
  in the Lie algebra, with `[X, Y] = X Y − Y X`.
* **The commutator, complex directions** (`complexRightDerivative_bracket`): on a closed real form,
  `R_Z R_W f − R_W R_Z f = R_{[Z, W]} f` for all complex matrices `Z`, `W`, for the complexified right derivatives of
  the book (`IsComplexRightDerivative`). With `Z = A + i B` and `W = C + i D`, both sides are
  `R_{[A,C]} f − R_{[B,D]} f + i (R_{[A,D]} f + R_{[B,C]} f)`, by the real case and linearity in the direction.

The sign is the expected one: right derivatives are left-invariant vector fields, and `[R_Z, R_W] = R_{[Z, W]}`.
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnGroups.Bracket

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul neg bracket)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove IsRightDerivative IsSmooth IsContinuousFunction
  IsComplexRightDerivative IsRealForm)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective toMatrix toMatrix_injective
  toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (expCurve exp_eq_expCurve ofMatrix toMatrix_ofMatrix toMatrix_add toMatrix_smul
  toMatrix_neg toMatrix_bracket complexHom_add complexHom_mul complexHom_imag bracket_expand)
open TheoryLayer.Proofs.FunctionsOnGroups.Linear (isSmooth_iff isSmooth_add isSmooth_smul)
open TheoryLayer.Proofs.FunctionsOnGroups.RightCalculus
open scoped Classical

set_option linter.unusedSectionVars false

attribute [local instance] finiteOfFinite fintypeOfFinite

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type} {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G)

/-! ## Smooth functions -/

/-- **The right derivative of a smooth function exists and is smooth.** -/
theorem exists_isRightDerivative_isSmooth {f : Elem G → J → N.C} (hf : IsSmooth hG f) (X : I → I → N.C)
    (hX : lieAlgebra G X) : ∃ f', IsRightDerivative hG f X hX f' ∧ IsSmooth hG f' := by
  have hcls := (isSmooth_iff hG f).1 hf
  obtain ⟨f', hf', -⟩ := hcls 1 X hX
  refine ⟨f', hf', (isSmooth_iff hG f').2 fun m => ?_⟩
  obtain ⟨f'', hf'', hm⟩ := hcls (m + 1) X hX
  rwa [IsRightDerivative.unique hG hf' hf'']

/-- **A right derivative of a smooth function is smooth.** -/
theorem isSmooth_of_isRightDerivative {f f' : Elem G → J → N.C} (hf : IsSmooth hG f) {X : I → I → N.C}
    {hX : lieAlgebra G X} (h : IsRightDerivative hG f X hX f') : IsSmooth hG f' := by
  obtain ⟨f'', hf'', hs⟩ := exists_isRightDerivative_isSmooth hG hf X hX
  rwa [IsRightDerivative.unique hG h hf'']

/-- **The complexified right derivative of a smooth function on a real form exists.** -/
theorem exists_isComplexRightDerivative (hR : IsRealForm G) {f : Elem G → J → N.C} (hf : IsSmooth hG f)
    (Z : I → I → N.C) : ∃ F, IsComplexRightDerivative hG f Z F := by
  obtain ⟨A, B, hA, hB, hZ⟩ := hR.1 Z
  obtain ⟨FA, hFA, -⟩ := exists_isRightDerivative_isSmooth hG hf A hA
  obtain ⟨FB, hFB, -⟩ := exists_isRightDerivative_isSmooth hG hf B hB
  exact ⟨_, A, hA, B, hB, FA, FB, hZ, hFA, hFB, rfl⟩

variable (hc : IsClosedMatrix G)

include hc in
/-- **A complexified right derivative of a smooth function is smooth**, for finitely many coordinates. -/
theorem isSmooth_of_isComplexRightDerivative [Fintype J] {f F : Elem G → J → N.C} (hf : IsSmooth hG f)
    {Z : I → I → N.C} (h : IsComplexRightDerivative hG f Z F) : IsSmooth hG F := by
  obtain ⟨A, hA, B, hB, FA, FB, -, hFA, hFB, rfl⟩ := h
  exact isSmooth_add hG hc (isSmooth_of_isRightDerivative hG hf hFA)
    (isSmooth_smul hG hc (imag N) (isSmooth_of_isRightDerivative hG hf hFB))

/-! ## Transport to Mathlib -/

/-- The set of the matrices of Mathlib of the elements of `G`. -/
def matSet : Set (Matrix I I ℂ) := Set.range (mat hG hc)

theorem isClosedMonoid_matSet : IsClosedMonoid (matSet hG hc) where
  isClosed := (isClosedEmbedding_mat hG hc).isClosed_range
  one_mem := ⟨1, mat_one hG hc⟩
  mul_mem := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨g * h, mat_mul hG hc g h⟩

/-- **The book's Lie algebra of `G` is the Lie algebra of `matSet`.** -/
theorem lieAlgebra_iff (X : I → I → N.C) : lieAlgebra G X ↔ toMatrix N X ∈ lieSet (matSet hG hc) := by
  constructor
  · intro hX t
    refine ⟨(⟨_, hX ((realEquiv N.R).symm t)⟩ : Elem G), ?_⟩
    show toMatrix N (TheoryLayer.LieAlgebra.exp X ((realEquiv N.R).symm t)) = _
    rw [exp_eq_expCurve, OrderRingIso.apply_symm_apply]
  · intro hX t
    obtain ⟨g, hg⟩ := hX (realEquiv N.R t)
    have e : (g : Elem G).val = TheoryLayer.LieAlgebra.exp X t :=
      toMatrix_injective N (by rw [exp_eq_expCurve]; exact hg)
    rw [← e]
    exact (g : Elem G).mem

/-- `g exp(x X)`, in terms of Mathlib. -/
theorem toMatrix_rightMove (g : Elem G) (X : I → I → N.C) (hX : lieAlgebra G X) (x : ℝ) :
    toMatrix N (rightMove hG g X hX ((realEquiv N.R).symm x)).val =
      toMatrix N g.val * expCurve (toMatrix N X) x := by
  show toMatrix N (product g.val (TheoryLayer.LieAlgebra.exp X _)) = _
  rw [toMatrix_product, exp_eq_expCurve, OrderRingIso.apply_symm_apply]

/-- **The coordinate `a` of `f`, as a function of Mathlib's matrices** (`0` outside `G`). -/
def sc (f : Elem G → J → N.C) (a : J) : Matrix I I ℂ → ℂ :=
  Function.extend (mat hG hc) (fun g => complexHom N (f g a)) 0

theorem sc_mat (f : Elem G → J → N.C) (a : J) (g : Elem G) :
    sc hG hc f a (toMatrix N g.val) = complexHom N (f g a) :=
  (mat_injective hG hc).extend_apply _ _ (g : Grp hG hc)

theorem continuousOn_sc {f : Elem G → J → N.C} (hf : IsContinuousFunction N f) (a : J) :
    ContinuousOn (sc hG hc f a) (matSet hG hc) := by
  have h := (isContinuousFunction_iff hG hc f).1 hf a
  rw [matSet, ← Set.image_univ, (isClosedEmbedding_mat hG hc).isInducing.continuousOn_image_iff]
  refine Continuous.continuousOn (h.congr fun g => ?_)
  exact (sc_mat hG hc f a g).symm

/-- **The book's right derivative is the right derivative of the helper**, coordinate by coordinate. -/
theorem hasRDeriv_sc {f f' : Elem G → J → N.C} {X : I → I → N.C} {hX : lieAlgebra G X}
    (h : IsRightDerivative hG f X hX f') (a : J) :
    HasRDeriv (matSet hG hc) (sc hG hc f a) (toMatrix N X) (sc hG hc f' a) := by
  have key : ∀ g : Elem G, HasDerivAt (fun t : ℝ => sc hG hc f a (toMatrix N g.val * expCurve (toMatrix N X) t))
      (sc hG hc f' a (toMatrix N g.val)) 0 := by
    intro g
    rw [sc_mat]
    refine (IsRightDerivative.hasDerivAt hG h g a).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show sc hG hc f a (toMatrix N g.val * expCurve (toMatrix N X) x) = _
    rw [← toMatrix_rightMove hG g X hX x, sc_mat]
  rintro _ ⟨g, rfl⟩
  exact key g

theorem isC1_sc {f : Elem G → J → N.C} (hf : IsSmooth hG f) (a : J) : IsC1 (matSet hG hc) (sc hG hc f a) := by
  refine ⟨continuousOn_sc hG hc ((isSmooth_iff hG f).1 hf 0) a, fun W hW => ?_⟩
  have hW' : lieAlgebra G (ofMatrix N W) := (lieAlgebra_iff hG hc _).2 (by rwa [toMatrix_ofMatrix])
  obtain ⟨f', hf', hs⟩ := exists_isRightDerivative_isSmooth hG hf _ hW'
  have h := hasRDeriv_sc hG hc hf' a
  rw [toMatrix_ofMatrix] at h
  exact ⟨_, h, continuousOn_sc hG hc ((isSmooth_iff hG f').1 hs 0) a⟩

/-- **The coordinates of a smooth function are of class `C²`.** -/
theorem isC2_sc {f : Elem G → J → N.C} (hf : IsSmooth hG f) (a : J) : IsC2 (matSet hG hc) (sc hG hc f a) := by
  refine ⟨continuousOn_sc hG hc ((isSmooth_iff hG f).1 hf 0) a, fun W hW => ?_⟩
  have hW' : lieAlgebra G (ofMatrix N W) := (lieAlgebra_iff hG hc _).2 (by rwa [toMatrix_ofMatrix])
  obtain ⟨f', hf', hs⟩ := exists_isRightDerivative_isSmooth hG hf _ hW'
  have h := hasRDeriv_sc hG hc hf' a
  rw [toMatrix_ofMatrix] at h
  exact ⟨_, h, isC1_sc hG hc hs a⟩

/-! ## Real directions -/

include hG hc in
/-- **The Lie algebra of a closed group of matrices is closed under commutators.** -/
theorem lieAlgebra_bracket_mem {X Y : I → I → N.C} (hX : lieAlgebra G X) (hY : lieAlgebra G Y) :
    lieAlgebra G (bracket X Y) := by
  rw [lieAlgebra_iff hG hc, toMatrix_bracket]
  exact bracket_mem_lieSet (isClosedMonoid_matSet hG hc) ((lieAlgebra_iff hG hc X).1 hX)
    ((lieAlgebra_iff hG hc Y).1 hY)

include hc in
/-- **The right derivative is additive in the direction**: `R_{X + Y} f = R_X f + R_Y f`. -/
theorem rightDerivative_add_dir {f : Elem G → J → N.C} (hf : IsSmooth hG f) {X Y : I → I → N.C}
    {hX : lieAlgebra G X} {hY : lieAlgebra G Y} {hXY : lieAlgebra G (add X Y)} {fX fY fS : Elem G → J → N.C}
    (hfX : IsRightDerivative hG f X hX fX) (hfY : IsRightDerivative hG f Y hY fY)
    (hfS : IsRightDerivative hG f (add X Y) hXY fS) (g : Elem G) (a : J) :
    complexHom N (fS g a) = complexHom N (fX g a) + complexHom N (fY g a) := by
  have h1 := (isC1_sc hG hc hf a).add_dir (isClosedMonoid_matSet hG hc) ((lieAlgebra_iff hG hc X).1 hX)
    ((lieAlgebra_iff hG hc Y).1 hY) (hasRDeriv_sc hG hc hfX a) (hasRDeriv_sc hG hc hfY a)
  have h2 := hasRDeriv_sc hG hc hfS a
  rw [toMatrix_add] at h2
  have h3 := h2.eq_on h1 (⟨g, rfl⟩ : toMatrix N g.val ∈ matSet hG hc)
  simpa only [sc_mat] using h3

include hc in
/-- **The right derivative is odd in the direction**: `R_{−X} f = −R_X f`. -/
theorem rightDerivative_neg_dir {f : Elem G → J → N.C} {X : I → I → N.C} {hX : lieAlgebra G X}
    {hN : lieAlgebra G (neg X)} {fX fN : Elem G → J → N.C} (hfX : IsRightDerivative hG f X hX fX)
    (hfN : IsRightDerivative hG f (neg X) hN fN) (g : Elem G) (a : J) :
    complexHom N (fN g a) = -complexHom N (fX g a) := by
  have h1 := (hasRDeriv_sc hG hc hfX a).smul_dir (-1)
  have h2 := hasRDeriv_sc hG hc hfN a
  rw [toMatrix_neg, ← neg_one_smul ℝ] at h2
  have h3 := h2.eq_on h1 (⟨g, rfl⟩ : toMatrix N g.val ∈ matSet hG hc)
  simpa only [sc_mat, neg_one_smul] using h3

include hc in
/-- **The commutator of right derivatives**: `R_X R_Y f − R_Y R_X f = R_{[X, Y]} f`, for a smooth function `f` on a
closed group of matrices and `X`, `Y` in its Lie algebra. Here `fY = R_Y f`, `fXY = R_X fY`, `fX = R_X f`,
`fYX = R_Y fX` and `fB = R_{[X, Y]} f`. -/
theorem rightDerivative_bracket {f : Elem G → J → N.C} (hf : IsSmooth hG f) {X Y : I → I → N.C}
    {hX : lieAlgebra G X} {hY : lieAlgebra G Y} {hXY : lieAlgebra G (bracket X Y)}
    {fX fY fXY fYX fB : Elem G → J → N.C} (hfY : IsRightDerivative hG f Y hY fY)
    (hfXY : IsRightDerivative hG fY X hX fXY) (hfX : IsRightDerivative hG f X hX fX)
    (hfYX : IsRightDerivative hG fX Y hY fYX) (hfB : IsRightDerivative hG f (bracket X Y) hXY fB) (g : Elem G)
    (a : J) : complexHom N (fXY g a) - complexHom N (fYX g a) = complexHom N (fB g a) := by
  have hB := hasRDeriv_sc hG hc hfB a
  rw [toMatrix_bracket] at hB
  have h := rderiv_bracket (isClosedMonoid_matSet hG hc) (isC2_sc hG hc hf a) ((lieAlgebra_iff hG hc X).1 hX)
    ((lieAlgebra_iff hG hc Y).1 hY) (hasRDeriv_sc hG hc hfX a) (hasRDeriv_sc hG hc hfY a)
    (hasRDeriv_sc hG hc hfXY a) (hasRDeriv_sc hG hc hfYX a) hB (⟨g, rfl⟩ : toMatrix N g.val ∈ matSet hG hc)
  simpa only [sc_mat] using h

/-- The right derivative of `f₁ + i f₂`, coordinate by coordinate. -/
theorem rightDerivative_combo {f₁ f₂ f₁' f₂' h' : Elem G → J → N.C} {X : I → I → N.C} {hX : lieAlgebra G X}
    (h1 : IsRightDerivative hG f₁ X hX f₁') (h2 : IsRightDerivative hG f₂ X hX f₂')
    (h0 : IsRightDerivative hG (fun g a => f₁ g a + imag N * f₂ g a) X hX h') (g : Elem G) (a : J) :
    complexHom N (h' g a) = complexHom N (f₁' g a) + Complex.I * complexHom N (f₂' g a) := by
  have e1 := (IsRightDerivative.hasDerivAt hG h1 g a).add
    ((IsRightDerivative.hasDerivAt hG h2 g a).const_mul Complex.I)
  have e0 := IsRightDerivative.hasDerivAt hG h0 g a
  simp only [map_add, map_mul, complexHom_imag] at e0
  exact e0.unique e1

/-! ## Complex directions -/

include hc in
/-- **The commutator of complexified right derivatives**: `R_Z R_W f − R_W R_Z f = R_{[Z, W]} f`, for a smooth
function `f` on a closed real form `G` and complex matrices `Z`, `W`, with `[Z, W] = Z W − W Z`. Here `DW = R_W f`,
`DZW = R_Z DW`, `DZ = R_Z f`, `DWZ = R_W DZ` and `Dbr = R_{[Z, W]} f`, in the sense of the book. -/
theorem complexRightDerivative_bracket (hR : IsRealForm G) {f : Elem G → J → N.C} (hf : IsSmooth hG f)
    {Z W : I → I → N.C} {DW DZW DZ DWZ Dbr : Elem G → J → N.C} (hW : IsComplexRightDerivative hG f W DW)
    (hZW : IsComplexRightDerivative hG DW Z DZW) (hZ : IsComplexRightDerivative hG f Z DZ)
    (hWZ : IsComplexRightDerivative hG DZ W DWZ) (hbr : IsComplexRightDerivative hG f (bracket Z W) Dbr)
    (g : Elem G) (a : J) :
    complexHom N (DZW g a) - complexHom N (DWZ g a) = complexHom N (Dbr g a) := by
  have hadd : ∀ X Y, lieAlgebra G X → lieAlgebra G Y → lieAlgebra G (add X Y) := fun _ _ hX hY =>
    lieAlgebra_add_mem_of_isClosed hG hc hX hY
  obtain ⟨C, hC, D, hD, FC, FD, hWeq, hFC, hFD, rfl⟩ := hW
  obtain ⟨A, hA, B, hB, GA, GB, hZeq, hGA, hGB, rfl⟩ := hZW
  obtain ⟨A', hA', B', hB', FA, FB, hZeq', hFA, hFB, rfl⟩ := hZ
  obtain ⟨C', hC', D', hD', HC, HD, hWeq', hHC, hHD, rfl⟩ := hWZ
  obtain ⟨P, hP, Q, hQ, FP, FQ, hbreq, hFP, hFQ, rfl⟩ := hbr
  obtain ⟨rfl, rfl⟩ := decompose_unique hR hadd hA' hB' hA hB (hZeq'.symm.trans hZeq)
  obtain ⟨rfl, rfl⟩ := decompose_unique hR hadd hC' hD' hC hD (hWeq'.symm.trans hWeq)
  -- the second derivatives
  have sFA := isSmooth_of_isRightDerivative hG hf hFA
  have sFB := isSmooth_of_isRightDerivative hG hf hFB
  have sFC := isSmooth_of_isRightDerivative hG hf hFC
  have sFD := isSmooth_of_isRightDerivative hG hf hFD
  obtain ⟨FAC, hFAC, -⟩ := exists_isRightDerivative_isSmooth hG sFC A' hA
  obtain ⟨FAD, hFAD, -⟩ := exists_isRightDerivative_isSmooth hG sFD A' hA
  obtain ⟨FBC, hFBC, -⟩ := exists_isRightDerivative_isSmooth hG sFC B' hB
  obtain ⟨FBD, hFBD, -⟩ := exists_isRightDerivative_isSmooth hG sFD B' hB
  obtain ⟨FCA, hFCA, -⟩ := exists_isRightDerivative_isSmooth hG sFA C' hC
  obtain ⟨FCB, hFCB, -⟩ := exists_isRightDerivative_isSmooth hG sFB C' hC
  obtain ⟨FDA, hFDA, -⟩ := exists_isRightDerivative_isSmooth hG sFA D' hD
  obtain ⟨FDB, hFDB, -⟩ := exists_isRightDerivative_isSmooth hG sFB D' hD
  have eGA := rightDerivative_combo hG hFAC hFAD hGA g a
  have eGB := rightDerivative_combo hG hFBC hFBD hGB g a
  have eHC := rightDerivative_combo hG hFCA hFCB hHC g a
  have eHD := rightDerivative_combo hG hFDA hFDB hHD g a
  -- the derivatives in the directions of the commutators
  have hAC := lieAlgebra_bracket_mem hG hc hA hC
  have hAD := lieAlgebra_bracket_mem hG hc hA hD
  have hBC := lieAlgebra_bracket_mem hG hc hB hC
  have hBD := lieAlgebra_bracket_mem hG hc hB hD
  have hnBD := lieAlgebra_neg_mem hBD
  obtain ⟨bAC, hbAC, -⟩ := exists_isRightDerivative_isSmooth hG hf _ hAC
  obtain ⟨bAD, hbAD, -⟩ := exists_isRightDerivative_isSmooth hG hf _ hAD
  obtain ⟨bBC, hbBC, -⟩ := exists_isRightDerivative_isSmooth hG hf _ hBC
  obtain ⟨bBD, hbBD, -⟩ := exists_isRightDerivative_isSmooth hG hf _ hBD
  obtain ⟨nBD, hnBD', -⟩ := exists_isRightDerivative_isSmooth hG hf _ hnBD
  have eAC := rightDerivative_bracket hG hc hf hFC hFAC hFA hFCA hbAC g a
  have eAD := rightDerivative_bracket hG hc hf hFD hFAD hFA hFDA hbAD g a
  have eBC := rightDerivative_bracket hG hc hf hFC hFBC hFB hFCB hbBC g a
  have eBD := rightDerivative_bracket hG hc hf hFD hFBD hFB hFDB hbBD g a
  have enBD := rightDerivative_neg_dir hG hc hbBD hnBD' g a
  -- the decomposition of `[Z, W]`
  have hP' := hadd _ _ hAC hnBD
  have hQ' := hadd _ _ hAD hBC
  have hdec : add P (smul (imag N) Q) = add (add (bracket A' C') (neg (bracket B' D')))
      (smul (imag N) (add (bracket A' D') (bracket B' C'))) := by
    rw [← hbreq, hZeq, hWeq]
    apply toMatrix_injective N
    simp only [toMatrix_bracket, toMatrix_add, toMatrix_smul, toMatrix_neg, complexHom_imag]
    rw [bracket_expand]
    simp only [smul_add]
    abel
  obtain ⟨rfl, rfl⟩ := decompose_unique hR hadd hP hQ hP' hQ' hdec
  have eP := rightDerivative_add_dir hG hc hf hbAC hnBD' hFP g a
  have eQ := rightDerivative_add_dir hG hc hf hbAD hbBC hFQ g a
  simp only [complexHom_add, complexHom_mul, complexHom_imag]
  rw [eGA, eGB, eHC, eHD, eP, eQ, enBD, ← eAC, ← eAD, ← eBC, ← eBD]
  linear_combination (complexHom N (FBD g a) - complexHom N (FDB g a)) * Complex.I_mul_I

include hc in
/-- The same as `complexRightDerivative_bracket`, in the book's complex numbers. -/
theorem complexRightDerivative_bracket' (hR : IsRealForm G) {f : Elem G → J → N.C} (hf : IsSmooth hG f)
    {Z W : I → I → N.C} {DW DZW DZ DWZ Dbr : Elem G → J → N.C} (hW : IsComplexRightDerivative hG f W DW)
    (hZW : IsComplexRightDerivative hG DW Z DZW) (hZ : IsComplexRightDerivative hG f Z DZ)
    (hWZ : IsComplexRightDerivative hG DZ W DWZ) (hbr : IsComplexRightDerivative hG f (bracket Z W) Dbr)
    (g : Elem G) (a : J) : DZW g a - DWZ g a = Dbr g a := by
  apply complexHom_injective N
  rw [map_sub]
  exact complexRightDerivative_bracket hG hc hR hf hW hZW hZ hWZ hbr g a

end TheoryLayer.Proofs.FunctionsOnGroups.Bracket
