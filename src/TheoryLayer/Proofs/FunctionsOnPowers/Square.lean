import Mathlib
import TheoryLayer.Books.FunctionsOnPowers
import TheoryLayer.Proofs.FunctionsOnGroups.Linear
import TheoryLayer.Proofs.FunctionsOnPowers.Group
import TheoryLayer.Proofs.FunctionsOnPowers.Smooth

/-!
# Square-integrable functions on the power `G^V`

Untrusted proof code, a helper of `TheoryLayer.Proofs.ArchimedeanDiscreteSeries`. For a closed group of matrices `G`
and a finite set `V`:

* **Square integrability on `G^V`, with Mathlib's Haar measure**: `IsSquareIntegrableOnPower f` is continuity
  together with `BddM haarP |f_j|²` for every coordinate `j` (`isSquareIntegrableOnPower_iff`, via
  `exists_eq_mul_haarP`), as `isSquareIntegrable_iff` of `FunctionsOnGroups/Linear.lean` for one group. Square
  integrability is therefore preserved by sums, complex multiples and left translations, and implied by the
  integrability of every `|f_j|²` (`isSquareIntegrableOnPower_of_integrable`).
* **On one group**, a square-integrable function of the book has integrable `|f_j|²` for Mathlib's Haar measure
  (`integrable_normSq_of_isSquareIntegrable`, from `integrable_of_bddM`: `G` is σ-compact).
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnPowers

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsSquareIntegrable IsContinuousFunction)
open TheoryLayer.FunctionsOnPowers (Power IsContinuousOnPower IsSquareIntegrableOnPower TestFunctionOnPower)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom)
open TheoryLayer.Proofs.LieAlgebra (realEquiv_normSq)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp IsClosedMatrix haarG)
open TheoryLayer.Proofs.FunctionsOnGroups.Linear (normSq_add_le continuous_normSq)
open scoped TheoryLayer.Proofs.FunctionsOnGroups
open MeasureTheory

set_option linter.unusedSectionVars false

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite_sq {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite_sq {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

/-! ## One group -/

section Group

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type} {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

/-- **A square-integrable function on a closed group of matrices has integrable `|f_j|²`** for Mathlib's Haar
measure. -/
theorem integrable_normSq_of_isSquareIntegrable {f : Elem G → J → N.C} (h : IsSquareIntegrable f) (j : J) :
    Integrable (fun g : Grp hG hc => Complex.normSq (complexHom N (f g j))) (haarG hG hc) := by
  obtain ⟨hfc, hb⟩ := (TheoryLayer.Proofs.FunctionsOnGroups.Linear.isSquareIntegrable_iff hG hc f).1 h
  exact integrable_of_bddM (continuous_normSq hG hc hfc j) (fun g => Complex.normSq_nonneg _) (hb j)

end Group

/-! ## The power -/

section Power

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type}
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) (hc : IsClosedMatrix G) {V : Type} [TheoryLayer.Sets.Finite V]

/-- **Square integrability on `G^V`, with Mathlib's Haar measure**: continuity and `BddM haarP` of every `|f_j|²`. -/
theorem isSquareIntegrableOnPower_iff (f : Power V G → J → N.C) :
    IsSquareIntegrableOnPower f ↔ IsContinuousOnPower N f ∧
      ∀ j, BddM (haarP hG hc V) (fun g => Complex.normSq (complexHom N (f g j))) := by
  constructor
  · rintro ⟨hfc, H, hH, hb⟩
    refine ⟨hfc, fun j => ?_⟩
    obtain ⟨M, hM⟩ := hb j
    obtain ⟨a, ha, hHa⟩ := exists_eq_mul_haarP hG hc V hH
    refine ⟨realEquiv N.R M / a, fun ψ hψc hψs hψ => ?_⟩
    let φ : TestFunctionOnPower N V G := ⟨_, isTestFunctionOnPower_of hG hc V ψ hψc hψs⟩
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
    have e : ∫ g, rfP hG hc V φ.val g ∂haarP hG hc V = ∫ g, ψ g ∂haarP hG hc V := by
      congr 1
      funext g
      exact OrderRingIso.apply_symm_apply (realEquiv N.R) (ψ g)
    rw [e] at h1
    rw [le_div_iff₀ ha]
    linarith
  · rintro ⟨hfc, hb⟩
    refine ⟨hfc, haarIntegralP hG hc V, isHaarIntegralP hG hc V, fun j => ?_⟩
    obtain ⟨M, hM⟩ := hb j
    refine ⟨(realEquiv N.R).symm M, fun φ hφ => ?_⟩
    have h1 := hM (rfP hG hc V φ.val) (continuous_testFunctionP hG hc V φ)
      (hasCompactSupport_testFunctionP hG hc V φ) fun g => ⟨by
        have := (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 (hφ g).1)
        rw [show (realEquiv N.R) Arithmetic.zero = 0 from map_zero _] at this
        exact this, by
        beta_reduce
        rw [rfP, ← realEquiv_normSq]
        exact (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 (hφ g).2)⟩
    refine (le_def _ _).1 ?_
    refine (map_le_map_iff (realEquiv N.R)).1 ?_
    rw [realEquiv_haarIntegralP, OrderRingIso.apply_symm_apply]
    exact h1

/-- **A continuous function on `G^V` whose `|f_j|²` are integrable for `haarP` is square integrable.** -/
theorem isSquareIntegrableOnPower_of_integrable {f : Power V G → J → N.C} (hf : IsContinuousOnPower N f)
    (hint : ∀ j, Integrable (fun g : PGrp hG hc V => Complex.normSq (complexHom N (f g j))) (haarP hG hc V)) :
    IsSquareIntegrableOnPower f :=
  (isSquareIntegrableOnPower_iff hG hc f).2 ⟨hf, fun j => bddM_of_integrable (hint j)⟩

theorem continuous_normSqP {f : Power V G → J → N.C} (hf : IsContinuousOnPower N f) (j : J) :
    Continuous (fun g : PGrp hG hc V => Complex.normSq (complexHom N (f g j))) :=
  Complex.continuous_normSq.comp ((isContinuousOnPower_iff hG hc V f).1 hf j)

include hG hc in
theorem isSquareIntegrableOnPower_zero :
    IsSquareIntegrableOnPower (fun _ _ => (0 : N.C) : Power V G → J → N.C) := by
  refine (isSquareIntegrableOnPower_iff hG hc _).2
    ⟨(isContinuousOnPower_iff hG hc V _).2 fun j => by simpa using continuous_const, fun j => ?_⟩
  exact bddM_mono (fun g => by simp) (bddM_zero _)

include hG hc in
theorem isSquareIntegrableOnPower_add {f f' : Power V G → J → N.C} (h : IsSquareIntegrableOnPower f)
    (h' : IsSquareIntegrableOnPower f') : IsSquareIntegrableOnPower (fun g a => f g a + f' g a) := by
  rw [isSquareIntegrableOnPower_iff hG hc] at h h' ⊢
  refine ⟨(isContinuousOnPower_iff hG hc V _).2 fun j => ?_, fun j => ?_⟩
  · simp only [map_add]
    exact ((isContinuousOnPower_iff hG hc V _).1 h.1 j).add ((isContinuousOnPower_iff hG hc V _).1 h'.1 j)
  refine bddM_mono (fun g => ?_) (bddM_add ((continuous_normSqP hG hc h.1 j).const_smul (2 : ℝ))
    (fun g => mul_nonneg zero_le_two (Complex.normSq_nonneg _))
    (fun g => mul_nonneg zero_le_two (Complex.normSq_nonneg _))
    (bddM_smul 2 zero_le_two (h.2 j)) (bddM_smul 2 zero_le_two (h'.2 j)))
  simp only [map_add]
  exact normSq_add_le _ _

include hG hc in
theorem isSquareIntegrableOnPower_smul (c : N.C) {f : Power V G → J → N.C} (h : IsSquareIntegrableOnPower f) :
    IsSquareIntegrableOnPower (fun g a => c * f g a) := by
  rw [isSquareIntegrableOnPower_iff hG hc] at h ⊢
  refine ⟨(isContinuousOnPower_iff hG hc V _).2 fun j => ?_, fun j => ?_⟩
  · simp only [map_mul]
    exact continuous_const.mul ((isContinuousOnPower_iff hG hc V _).1 h.1 j)
  refine bddM_mono (fun g => ?_) (bddM_smul _ (Complex.normSq_nonneg (complexHom N c)) (h.2 j))
  simp only [map_mul, le_refl]

include hc in
theorem isSquareIntegrableOnPower_lmulP (k : Power V G) {f : Power V G → J → N.C}
    (h : IsSquareIntegrableOnPower f) : IsSquareIntegrableOnPower (fun g => f (lmulP hG k g)) := by
  rw [isSquareIntegrableOnPower_iff hG hc] at h ⊢
  let k' : PGrp hG hc V := k
  refine ⟨(isContinuousOnPower_iff hG hc V _).2 fun j => ?_, fun j => bddM_translate k' (h.2 j)⟩
  exact ((isContinuousOnPower_iff hG hc V _).1 h.1 j).comp
    (continuous_const.mul continuous_id : Continuous fun g : PGrp hG hc V => k' * g)

end Power

end TheoryLayer.Proofs.FunctionsOnPowers
