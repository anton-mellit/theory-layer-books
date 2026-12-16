import Mathlib
import TheoryLayer.Proofs.FunctionsOnGroups
import TheoryLayer.Proofs.Representations

/-!
# Smooth functions on a closed group of matrices, from smooth functions on an open set of matrices

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. Let `F` be a function on complex
matrices with values in `ℂ^J`, smooth (over `ℝ`) on an open set `Ω` which contains the group `G`. The function
`ofF F : G → (N.C)^J` is its restriction, carried to the book's complex numbers. Then:

* `isRightDerivative_ofF`: the right derivative of `ofF F` in the direction `X` is `ofF` of `M ↦ dF(M)(M X)`;
* `isSmooth_ofF`: `ofF F` is smooth in the sense of the book (by induction: the right derivative of a smooth `F` is
  again smooth on `Ω`); the classes `Cᵏ` of the book are defined by recursion (`cls`);
* `complexRightDerivative_ofF`: the complexified right derivative at `Z = A + i B` is `ofF` of
  `M ↦ dF(M)(M A) + i dF(M)(M B)`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Smooth

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove IsRightDerivative IsSmooth IsClasses
  IsContinuousFunction IsComplexRightDerivative IsRealForm complexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (exp_eq complexHom_symm complexHom_add complexHom_mul complexHom_imag)
open TheoryLayer.Proofs.Representations (complexEquiv)
open TheoryLayer.Proofs.FunctionsOnGroups (isRightDerivative_iff isContinuousFunction_iff Grp mat continuous_mat
  IsClosedMatrix)
open Matrix.Norms.L2Operator
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

variable [TheoryLayer.LieAlgebra.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] {J : Type} [Fintype J]
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G)

/-- The restriction of a function `F` of matrices to `G`, with values carried to the book's complex numbers. -/
def ofF (F : Matrix I I ℂ → J → ℂ) : Elem G → J → N.C :=
  fun g j => (complexEquiv N).symm (F (toMatrix N g.val) j)

theorem complexHom_ofF (F : Matrix I I ℂ → J → ℂ) (g : Elem G) (j : J) :
    complexHom N (ofF F g j) = F (toMatrix N g.val) j :=
  complexHom_symm (N := N) _

theorem ofF_injective {F F' : Matrix I I ℂ → J → ℂ} (h : ∀ g : Elem G, ∀ j, F (toMatrix N g.val) j =
    F' (toMatrix N g.val) j) : (ofF F : Elem G → J → N.C) = ofF F' := by
  funext g j
  simp only [ofF, h g j]

variable {Ω : Set (Matrix I I ℂ)}

/-- **The right derivative of the restriction of a smooth function.** -/
theorem isRightDerivative_ofF {F : Matrix I I ℂ → J → ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hGΩ : ∀ g : Elem G, toMatrix N g.val ∈ Ω) (X : I → I → N.C) (hX : lieAlgebra G X) :
    IsRightDerivative hG (ofF F) X hX (ofF fun M => fderiv ℝ F M (M * toMatrix N X)) := by
  rw [isRightDerivative_iff]
  intro g a
  simp only [complexHom_ofF]
  set G0 := toMatrix N g.val
  set X0 := toMatrix N X
  have hcurve : ∀ x : ℝ, toMatrix N (rightMove hG g X hX ((realEquiv N.R).symm x)).val =
      G0 * NormedSpace.exp (x • X0) := by
    intro x
    show toMatrix N (product g.val (TheoryLayer.LieAlgebra.exp X _)) = _
    rw [toMatrix_product, exp_eq, OrderRingIso.apply_symm_apply]
  simp only [hcurve]
  have hγ : HasDerivAt (fun x : ℝ => G0 * NormedSpace.exp (x • X0)) (G0 * X0) 0 := by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X0 (0 : ℝ)).const_mul G0
    simpa using this
  have hFd : HasFDerivAt F (fderiv ℝ F G0) G0 :=
    ((hF.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (hGΩ g))).hasFDerivAt
  have hcomp := hFd.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  exact (hasDerivAt_pi.1 hcomp) a


include hG in
/-- **The restriction of a function continuous on `Ω` is continuous.** -/
theorem isContinuousFunction_ofF (hc : IsClosedMatrix G) {F : Matrix I I ℂ → J → ℂ} (hF : ContinuousOn F Ω)
    (hGΩ : ∀ g : Elem G, toMatrix N g.val ∈ Ω) : IsContinuousFunction N (ofF F : Elem G → J → N.C) := by
  rw [isContinuousFunction_iff hG hc]
  intro j
  have : Continuous fun g : Grp hG hc => F (mat hG hc g) :=
    hF.comp_continuous (continuous_mat hG hc) (fun g => hGΩ g)
  refine ((continuous_apply j).comp this).congr fun g => ?_
  exact (complexHom_ofF F (g : Elem G) j).symm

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

theorem contDiffOn_rightDeriv {F : Matrix I I ℂ → J → ℂ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (X0 : Matrix I I ℂ) : ContDiffOn ℝ ∞ (fun M => fderiv ℝ F M (M * X0)) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have h2 : ContDiff ℝ ∞ (fun M : Matrix I I ℂ => M * X0) :=
    (((ContinuousLinearMap.mul ℂ (Matrix I I ℂ)).flip X0).restrictScalars ℝ).contDiff
  exact h1.clm_apply h2.contDiffOn

theorem mem_cls (hc : IsClosedMatrix G) (hΩ : IsOpen Ω) (hGΩ : ∀ g : Elem G, toMatrix N g.val ∈ Ω) :
    ∀ m : ℕ, ∀ F : Matrix I I ℂ → J → ℂ, ContDiffOn ℝ ∞ F Ω → cls hG m (ofF F)
  | 0 => fun _ hF => isContinuousFunction_ofF hG hc hF.continuousOn hGΩ
  | m + 1 => fun _ hF X hX => ⟨_, isRightDerivative_ofF hG hΩ hF hGΩ X hX,
      mem_cls hc hΩ hGΩ m _ (contDiffOn_rightDeriv hΩ hF _)⟩

/-- **The restriction of a smooth function is smooth** in the sense of the book. -/
theorem isSmooth_ofF (hc : IsClosedMatrix G) {F : Matrix I I ℂ → J → ℂ} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (hGΩ : ∀ g : Elem G, toMatrix N g.val ∈ Ω) : IsSmooth hG (ofF F) :=
  fun _ _ => ⟨bookCls hG, isClasses_bookCls hG, mem_cls hG hc hΩ hGΩ _ F hF⟩

/-- **The complexified right derivative of the restriction of a smooth function**, at `Z = A + i B`. -/
theorem complexRightDerivative_ofF [TheoryLayer.FunctionsOnGroups.Claims]
    (hc : TheoryLayer.FunctionsOnGroups.IsClosedSet G) (hR : IsRealForm G) {F : Matrix I I ℂ → J → ℂ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω) (hGΩ : ∀ g : Elem G, toMatrix N g.val ∈ Ω)
    (hf : IsSmooth hG (ofF F)) (Z A B : I → I → N.C) (hA : lieAlgebra G A) (hB : lieAlgebra G B)
    (hZ : Z = add A (smul (imag N) B)) :
    complexRightDerivative hG hc hR (ofF F) hf Z =
      ofF (fun M j => fderiv ℝ F M (M * toMatrix N A) j + Complex.I * fderiv ℝ F M (M * toMatrix N B) j) := by
  unfold complexRightDerivative
  symm
  apply TheoryLayer.Proofs.Logic.eq_the
  refine ⟨A, hA, B, hB, _, _, hZ, isRightDerivative_ofF hG hΩ hF hGΩ A hA,
    isRightDerivative_ofF hG hΩ hF hGΩ B hB, ?_⟩
  funext g a
  apply (complexEquiv N).injective
  show complexHom N _ = complexHom N (Arithmetic.add _ (Arithmetic.mul _ _))
  rw [complexHom_add, complexHom_mul, complexHom_imag, complexHom_ofF, complexHom_ofF, complexHom_ofF]

end TheoryLayer.Proofs.DiscreteSeries.Smooth
