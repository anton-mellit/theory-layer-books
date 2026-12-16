import Mathlib
import TheoryLayer.Proofs.Examples.Core

/-!
# Proof of the example `BoundedSupportRankOne` of the book `DiscreteSeries`

Untrusted proof code. Let `f : U(1,1) → A ⊗ B` be smooth, covariant, satisfy the equations, and vanish where some
`|g_rs|² > c`, with `a₁ ≠ b₁`. The spaces `A`, `B` are one-dimensional (`subsingleton_of_irreducible`), so `f` is one
scalar function `φ`. Smoothness gives the right derivatives `DA`, `DB` of `φ` in the directions `A₀`, `B₀`, with `DB`
continuous. By `equationsRankOne`, for `a₁ > b₁` the equations say `R₁₂ f = 0`, that is `DA + i DB = 0` since
`E₁₂ = A₀ + i B₀`; covariance with `A(k) = kᵃ` (`entry_of_highest`) gives the covariance of `φ` for the character
`k ↦ k₁ᵃ k₂ᵇ`. Then `Core.eq_zero` gives `φ = 0`. For `a₁ < b₁` the equations say `R₂₁ f = 0`, with
`E₂₁ = A₀ + i (−B₀)`; the complex conjugate `φ̄` then satisfies the hypotheses of `Core.eq_zero` for the weights
`(−a₁, −b₁)`.
-/

namespace TheoryLayer.Proofs.Examples.BoundedSupport

open TheoryLayer.Numbers (NumberSystem Arithmetic)
open TheoryLayer.Sets (Elem Subset Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul neg)
open TheoryLayer.Representations (IsIrreducible zero)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.DiscreteSeries (unitaryPQ Idx maxCompact kron IsCovariant IsUpperBlock IsLowerBlock
  SatisfiesEquations)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove IsRightDerivative IsSmooth IsContinuousFunction
  IsRealForm complexRightDerivative IsClosedSet)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product
  unitary_iff_toMatrix)
open TheoryLayer.Proofs.LieAlgebra (complexHom_add complexHom_mul complexHom_imag complexHom_symm toMatrix_neg
  realEquiv_normSq exp_eq)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp isContinuousFunction_iff IsClosedMatrix lieAlgebra_neg_mem)
open TheoryLayer.Proofs.Examples.U11
open TheoryLayer.Proofs.Examples.Core
open TheoryLayer.Proofs.Examples.DiscreteSeries (subsingleton_of_irreducible entry_of_highest nonempty_of_irreducible
  val_one equationsRankOne)
open scoped _root_.Topology

set_option linter.unusedSectionVars false

/-- The book's integer `1`. -/
local notation "𝟏" => TheoryLayer.Numbers.Arithmetic.one

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} [TheoryLayer.Sets.Finite (Ix N)]

/-! ## Right derivatives from smoothness -/

section Smooth

variable {hG : IsMatrixGroup (unitaryPQ N 𝟏 𝟏)} {J : Type}

/-- A smooth function has a continuous right derivative in every direction of the Lie algebra. -/
theorem exists_rightDerivative {f : Elem (unitaryPQ N 𝟏 𝟏) → J → N.C} (hf : IsSmooth hG f)
    (X : Ix N → Ix N → N.C) (hX : lieAlgebra (unitaryPQ N 𝟏 𝟏) X) :
    ∃ F, IsRightDerivative hG f X hX F ∧ IsContinuousFunction N F := by
  have h0 : TheoryLayer.Numbers.Order.lt (Arithmetic.zero : N.Z) Arithmetic.zero ∨
      (Arithmetic.zero : N.Z) = Arithmetic.zero := Or.inr rfl
  have h1 : TheoryLayer.Numbers.Order.lt (Arithmetic.zero : N.Z) (Arithmetic.add Arithmetic.zero Arithmetic.one) ∨
      (Arithmetic.zero : N.Z) = Arithmetic.add Arithmetic.zero Arithmetic.one := by
    refine (le_def _ _).2 ?_
    show (0 : N.Z) ≤ 0 + 1
    rw [zero_add]
    exact zero_le_one
  obtain ⟨C, hC, hfC⟩ := hf _ h1
  obtain ⟨F, hF, hFC⟩ := (hC.2 Arithmetic.zero h0 f).1 hfC X hX
  exact ⟨F, hF, (hC.1 F).1 hFC⟩

/-- **The complexified right derivative at `Z = X + i Y`** is `R_X f + i R_Y f`. -/
theorem complexRightDerivative_eq (hc : IsClosedSet (unitaryPQ N 𝟏 𝟏)) (hR : IsRealForm (unitaryPQ N 𝟏 𝟏))
    {f : Elem (unitaryPQ N 𝟏 𝟏) → J → N.C} (hf : IsSmooth hG f) {Z X Y : Ix N → Ix N → N.C}
    (hX : lieAlgebra (unitaryPQ N 𝟏 𝟏) X) (hY : lieAlgebra (unitaryPQ N 𝟏 𝟏) Y) (hZ : Z = add X (smul (imag N) Y))
    {FX FY : Elem (unitaryPQ N 𝟏 𝟏) → J → N.C} (hFX : IsRightDerivative hG f X hX FX)
    (hFY : IsRightDerivative hG f Y hY FY) :
    complexRightDerivative hG hc hR f hf Z = fun g a => Arithmetic.add (FX g a) (Arithmetic.mul (imag N) (FY g a)) := by
  unfold complexRightDerivative
  symm
  apply TheoryLayer.Proofs.Logic.eq_the
  exact ⟨X, hX, Y, hY, FX, FY, hZ, hFX, hFY, rfl⟩

end Smooth

/-! ## The scalar function -/

section Scalar

variable {hG : IsMatrixGroup (unitaryPQ N 𝟏 𝟏)} {J : Type} [Fintype J]

/-- The right derivative of one coordinate, in Mathlib's form. -/
theorem hasDerivAt_coord {f F : Elem (unitaryPQ N 𝟏 𝟏) → J → N.C} {X : Ix N → Ix N → N.C}
    {hX : lieAlgebra (unitaryPQ N 𝟏 𝟏) X} (h : IsRightDerivative hG f X hX F) (j : J)
    (hX' : lieAlgebra (unitaryPQ N 𝟏 𝟏) X) (g : Elem (unitaryPQ N 𝟏 𝟏)) :
    HasDerivAt (fun x : ℝ => complexHom N (f (rightMove hG g X hX' ((realEquiv N.R).symm x)) j))
      (complexHom N (F g j)) 0 :=
  TheoryLayer.Proofs.FunctionsOnGroups.IsRightDerivative.hasDerivAt hG h g j

/-- Moving along `−B₀` is moving backwards along `B₀`. -/
theorem rightMove_neg (g : Elem (unitaryPQ N 𝟏 𝟏)) (hX : lieAlgebra (unitaryPQ N 𝟏 𝟏) (neg B₀)) (x : ℝ) :
    rightMove hG g (neg B₀) hX ((realEquiv N.R).symm x) = rightMove hG g B₀ lie_B₀ ((realEquiv N.R).symm (-x)) := by
  apply Elem_ext
  rw [Mg_rightMove, Mg_rightMove, toMatrix_neg, OrderRingIso.apply_symm_apply, OrderRingIso.apply_symm_apply,
    smul_neg, neg_smul]

end Scalar

/-! ## Covariance -/

section Covariance

variable [TheoryLayer.Sets.Finite (Index N 𝟏)] {JA JB : Type} [TheoryLayer.Sets.Finite JA]
  [TheoryLayer.Sets.Finite JB]

theorem complexHom_pw (z : N.C) (n : N.Z) :
    complexHom N (TheoryLayer.Proofs.HighestWeight.pw N z n) = complexHom N z ^ intEquiv N.Z n :=
  complexHom_symm _

/-- A one-by-one unitary matrix. -/
noncomputable def unit1 (z : N.C) (hz : star (complexHom N z) * complexHom N z = 1) : Un N 𝟏 :=
  ⟨fun _ _ => z, by
    have := TheoryLayer.Proofs.LinearAlgebra.finite_of_finite (Index N 𝟏)
    let _ : Fintype (Index N 𝟏) := Fintype.ofFinite _
    classical
    rw [unitary_iff_toMatrix]
    have : Subsingleton (Index N 𝟏) := TheoryLayer.Proofs.Examples.DiscreteSeries.subsingleton_index
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst hij
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i, Matrix.one_apply_eq]
    simpa [toMatrix_apply] using hz⟩

/-- **The covariance of the scalar function** `φ = f(·)_{(α, β)}`: `k₁ᵃ k₂ᵇ φ(g k) = φ(g)` for diagonal `k`. -/
theorem cov_scalar (a b : Weight N 𝟏) (A : Un N 𝟏 → JA → JA → N.C) (B : Un N 𝟏 → JB → JB → N.C)
    (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A)
    (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b)
    (f : Elem (unitaryPQ N 𝟏 𝟏) → Pair JA JB → N.C) (hcov : IsCovariant A B f) (α : JA) (β : JB)
    (i : Index N 𝟏) (g g' k : Elem (unitaryPQ N 𝟏 𝟏)) (hk : g'.val = product g.val k.val)
    (h21 : Mg k e₂ e₁ = 0) (h12 : Mg k e₁ e₂ = 0) :
    Mg k e₁ e₁ ^ intEquiv N.Z (a i) * Mg k e₂ e₂ ^ intEquiv N.Z (b i) * complexHom N (f g' ⟨α, β⟩) =
      complexHom N (f g ⟨α, β⟩) := by
  have hsA := subsingleton_of_irreducible A hA hAi
  have hsB := subsingleton_of_irreducible B hB hBi
  obtain ⟨-, hn1, hn2⟩ := (eqs_Mg k).diag_of_21 h21
  have h21' : k.val e₂ e₁ = Arithmetic.zero := (map_eq_zero_iff _ (TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N)).1 h21
  have h12' : k.val e₁ e₂ = Arithmetic.zero := (map_eq_zero_iff _ (TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N)).1 h12
  let kK : Elem (maxCompact N 𝟏 𝟏) := ⟨k.val, k.mem, fun r s hrs => by
    rw [val_le_one_iff, val_le_one_iff] at hrs
    rcases hrs with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · rcases ix_cases s with rfl | rfl
      · exact absurd rfl hs
      · rw [hr]; exact h12'
    · rcases ix_cases r with rfl | rfl
      · exact absurd rfl hr
      · rw [hs]; exact h21'⟩
  let kp : Un N 𝟏 := unit1 (k.val e₁ e₁) hn1
  let kq : Un N 𝟏 := unit1 (k.val e₂ e₂) hn2
  have hup : IsUpperBlock kK.val kp.val := by
    intro i' i'' r r' hr hr'
    rw [val_one] at hr hr'
    have e1 : r = e₁ := TheoryLayer.Proofs.Fields.Elem.ext' hr
    have e2 : r' = e₁ := TheoryLayer.Proofs.Fields.Elem.ext' hr'
    rw [e1, e2]
    rfl
  have hlow : IsLowerBlock kK.val kq.val := by
    intro j' j'' r r' hr hr'
    rw [val_one] at hr hr'
    have e1 : r = e₂ := TheoryLayer.Proofs.Fields.Elem.ext' hr
    have e2 : r' = e₂ := TheoryLayer.Proofs.Fields.Elem.ext' hr'
    rw [e1, e2]
    rfl
  have h := congrFun (hcov g g' kK kp kq hk hup hlow) ⟨α, β⟩
  have := TheoryLayer.Proofs.LinearAlgebra.finite_of_finite (Pair JA JB)
  let _ : Fintype (Pair JA JB) := Fintype.ofFinite _
  have : Subsingleton (Pair JA JB) := TheoryLayer.Proofs.Examples.DiscreteSeries.subsingleton_pair
  rw [TheoryLayer.Proofs.LinearAlgebra.apply_eq] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h
  rw [Fintype.sum_subsingleton _ ⟨α, β⟩] at h
  have hA' := entry_of_highest A hA hAi a hAw kp i α α
  have hB' := entry_of_highest B hB hBi b hBw kq i β β
  have e := congrArg (complexHom N) h
  simp only [kron] at e
  rw [hA', hB'] at e
  rw [map_mul, complexHom_mul, complexHom_pw, complexHom_pw] at e
  exact e

end Covariance

/-! ## The example -/

/-- **Cut-off functions are not solutions** (`BoundedSupportRankOne`). -/
theorem main : TheoryLayer.DiscreteSeries.BoundedSupportRankOne := by
  intro N _ _ hG hc hR a b JA JB _ _ A B hA hB hAi hAw hBi hBw hab f hf hcov hSE c hsupp
  have hc' : IsClosedMatrix (unitaryPQ N 𝟏 𝟏) := hc
  let i : Index N 𝟏 := ⟨𝟏, Or.inr rfl, Or.inr rfl⟩
  have hsA := subsingleton_of_irreducible A hA hAi
  have hsB := subsingleton_of_irreducible B hB hBi
  obtain ⟨α⟩ := nonempty_of_irreducible A hAi
  obtain ⟨β⟩ := nonempty_of_irreducible B hBi
  have := TheoryLayer.Proofs.LinearAlgebra.finite_of_finite (Pair JA JB)
  let _ : Fintype (Pair JA JB) := Fintype.ofFinite _
  have hsP : Subsingleton (Pair JA JB) := TheoryLayer.Proofs.Examples.DiscreteSeries.subsingleton_pair
  -- the scalar function and its right derivatives
  let φ : Elem (unitaryPQ N 𝟏 𝟏) → ℂ := fun g => complexHom N (f g ⟨α, β⟩)
  obtain ⟨FA, hFA, -⟩ := exists_rightDerivative hf A₀ lie_A₀
  obtain ⟨FB, hFB, hFBc⟩ := exists_rightDerivative hf B₀ lie_B₀
  obtain ⟨FB', hFB', -⟩ := exists_rightDerivative hf (neg B₀) (lieAlgebra_neg_mem lie_B₀)
  let DA : Elem (unitaryPQ N 𝟏 𝟏) → ℂ := fun g => complexHom N (FA g ⟨α, β⟩)
  let DB : Elem (unitaryPQ N 𝟏 𝟏) → ℂ := fun g => complexHom N (FB g ⟨α, β⟩)
  have hDA : ∀ g, HasDerivAt (fun x : ℝ => φ (rightMove hG g A₀ lie_A₀ ((realEquiv N.R).symm x))) (DA g) 0 :=
    fun g => hasDerivAt_coord hFA ⟨α, β⟩ lie_A₀ g
  have hDB : ∀ g, HasDerivAt (fun x : ℝ => φ (rightMove hG g B₀ lie_B₀ ((realEquiv N.R).symm x))) (DB g) 0 :=
    fun g => hasDerivAt_coord hFB ⟨α, β⟩ lie_B₀ g
  have hDBc : Continuous (fun g : Grp hG hc' => DB g) := (isContinuousFunction_iff hG hc' FB).1 hFBc ⟨α, β⟩
  have hDB' : ∀ g, complexHom N (FB' g ⟨α, β⟩) = -DB g := by
    intro g
    have h1 := hasDerivAt_coord hFB' ⟨α, β⟩ (lieAlgebra_neg_mem lie_B₀) g
    have h2 := (hDB g).scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
    rw [neg_one_smul] at h2
    refine h1.unique ?_
    convert h2 using 1
    funext x
    simp only [Function.comp_apply]
    rw [rightMove_neg]
  -- the equations
  have heqs := (equationsRankOne N hG hc hR a b JA JB A B hA hB hAi hAw hBi hBw f hf).1 hSE
  have hzero : ∀ x : Pair JA JB, complexHom N (zero N x) = 0 := fun x => map_zero (complexHom N)
  have heq_of : ∀ {Y : Ix N → Ix N → N.C} (hY : lieAlgebra (unitaryPQ N 𝟏 𝟏) Y)
      {FY : Elem (unitaryPQ N 𝟏 𝟏) → Pair JA JB → N.C} (hFY : IsRightDerivative hG f Y hY FY)
      (g : Elem (unitaryPQ N 𝟏 𝟏)) {Z : Ix N → Ix N → N.C} (hZ : Z = add A₀ (smul (imag N) Y)),
      complexRightDerivative hG hc hR f hf Z g = zero N → DA g + Complex.I * complexHom N (FY g ⟨α, β⟩) = 0 := by
    intro Y hY FY hFY g Z hZ h
    rw [complexRightDerivative_eq hc hR hf lie_A₀ hY hZ hFA hFY] at h
    have h' := congrArg (complexHom N) (congrFun h ⟨α, β⟩)
    rw [complexHom_add, complexHom_mul, complexHom_imag, hzero] at h'
    exact h'
  -- the support
  have hS : ∀ g, realEquiv N.R c < Complex.normSq (Mg g e₁ e₁) → φ g = 0 := by
    intro g hg
    have h := hsupp g e₁ e₁ ((TheoryLayer.Proofs.LieAlgebra.lt_iff _ _).2 (by rw [realEquiv_normSq]; exact hg))
    show complexHom N (f g ⟨α, β⟩) = 0
    rw [h, hzero]
  -- the scalar function vanishes
  have hφ : ∀ g, φ g = 0 := by
    rcases lt_or_gt_of_ne (hab i i) with hlt | hgt
    · -- `a₁ < b₁`: the complex conjugate
      have H : Hyp hG hc' (-intEquiv N.Z (a i)) (-intEquiv N.Z (b i)) (fun g => star (φ g)) (fun g => star (DA g))
          (fun g => star (DB g)) (realEquiv N.R c) :=
        { hA := fun g => (hDA g).star
          hB := fun g => (hDB g).star
          hBc := continuous_star.comp hDBc
          heq := fun g => by
            have h := heq_of (lieAlgebra_neg_mem lie_B₀) hFB' g elementary21_eq
              ((heqs g i i e₁ e₂ rfl rfl).1 hlt)
            rw [hDB'] at h
            have h' := congrArg star h
            simp only [star_add, star_mul', star_neg, Complex.star_def, Complex.conj_I, map_zero] at h'
            simp only [Complex.star_def]
            linear_combination h'
          hcov := fun g g' k hk h21 h12 => by
            have hc' := cov_scalar a b A B hA hB hAi hAw hBi hBw f hcov α β i g g' k hk h21 h12
            obtain ⟨-, hn1, hn2⟩ := (eqs_Mg k).diag_of_21 h21
            have hs1 : star (Mg k e₁ e₁) = (Mg k e₁ e₁)⁻¹ := eq_inv_of_mul_eq_one_left hn1
            have hs2 : star (Mg k e₂ e₂) = (Mg k e₂ e₂)⁻¹ := eq_inv_of_mul_eq_one_left hn2
            show _ = star (complexHom N (f g ⟨α, β⟩))
            rw [← hc', star_mul', star_mul', star_zpow₀, star_zpow₀, hs1, hs2, inv_zpow', inv_zpow']
          hsupp := fun g hg => by rw [hS g hg, star_zero] }
      intro g
      exact star_eq_zero.1 (eq_zero H g)
    · -- `a₁ > b₁`
      have H : Hyp hG hc' (intEquiv N.Z (a i)) (intEquiv N.Z (b i)) φ DA DB (realEquiv N.R c) :=
        { hA := hDA
          hB := hDB
          hBc := hDBc
          heq := fun g => heq_of lie_B₀ hFB g elementary12_eq ((heqs g i i e₁ e₂ rfl rfl).2 hgt)
          hcov := fun g g' k hk h21 h12 => cov_scalar a b A B hA hB hAi hAw hBi hBw f hcov α β i g g' k hk h21 h12
          hsupp := hS }
      exact eq_zero H
  funext g x
  have hx : x = ⟨α, β⟩ := Subsingleton.elim _ _
  subst hx
  apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
  rw [hzero]
  exact hφ g

end TheoryLayer.Proofs.Examples.BoundedSupport

/-- **`BoundedSupportRankOne`**: a smooth covariant function on `U(1,1)` satisfying the equations, with `a₁ ≠ b₁`,
which vanishes outside a bounded set of matrices, is zero. -/
theorem TheoryLayer.Proofs.Examples.DiscreteSeries.boundedSupportRankOne [TheoryLayer.DiscreteSeries.Claims1] :
    TheoryLayer.DiscreteSeries.BoundedSupportRankOne :=
  TheoryLayer.Proofs.Examples.BoundedSupport.main

/-- **The examples of the book `DiscreteSeries`.** -/
theorem TheoryLayer.Proofs.Examples.DiscreteSeries.examples [TheoryLayer.DiscreteSeries.Claims1] :
    TheoryLayer.DiscreteSeries.Examples where
  gapRankOne := TheoryLayer.Proofs.Examples.DiscreteSeries.gapRankOne
  equationsRankOne := TheoryLayer.Proofs.Examples.DiscreteSeries.equationsRankOne
  boundedSupportRankOne := TheoryLayer.Proofs.Examples.DiscreteSeries.boundedSupportRankOne
