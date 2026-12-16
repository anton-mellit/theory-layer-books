import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Reduced

/-!
# The standard module of `gl_p` is a unitary highest weight module

Untrusted proof code. A check that the notion `IsUnitaryHW` is not empty and that its conventions are consistent.

Let `n` be a finite linearly ordered set with first element `i₀`, and `M = ℂⁿ` with the standard inner product and
the standard basis `e_i`. The matrix units `E_ij x = x_j e_i` satisfy `E_ab E_cd = δ_bc E_ad`, hence the
commutation relations of a gl-family, and `E_ij* = E_ji`. The vector `e_{i₀}` is killed by `E_ij` for `i < j`
(then `j ≠ i₀`), has weight `(1, 0, …, 0)`, and generates `M` because `E_{i i₀} e_{i₀} = e_i`
(`isUnitaryHW_std`).

For this module `IsPlus` and `IsMinus` hold for the first row, where `l = 0`. So the existence theorems of this
folder give the eigenvalue `1` of `act 𝔸ᵀ` on `V ⊗ V` (`std_hasEigenvalue_plus`; `act 𝔸ᵀ` is the flip, and this
is the symmetric square) and the eigenvalue `p` of `act 𝔸` on `V ⊗ V*` (`std_hasEigenvalue_minus`; this is the
trivial module, spanned by `Σ_i e_i ⊗ e_i*`).

Not formalised here: if `p ≥ 2`, `IsPlus` also holds for the second row and `IsMinus` for the last row, which gives
the remaining eigenvalues `−1` (the exterior square) and `0` (the trace-free matrices).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial
open scoped InnerProductSpace

variable {n : Type} [Fintype n] [LinearOrder n]

/-- The matrix units on `ℂⁿ`: `E_ij x = x_j e_i`. -/
def stdE (i j : n) : Module.End ℂ (EuclideanSpace ℂ n) :=
  (EuclideanSpace.proj j : EuclideanSpace ℂ n →L[ℂ] ℂ).toLinearMap.smulRight (EuclideanSpace.single i (1 : ℂ))

omit [Fintype n] in
theorem stdE_apply (i j : n) (x : EuclideanSpace ℂ n) : stdE i j x = x j • EuclideanSpace.single i (1 : ℂ) :=
  rfl

omit [Fintype n] in
theorem stdE_mul (a b c d : n) : stdE a b * stdE c d = if b = c then stdE a d else 0 := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, stdE_apply, stdE_apply]
  split_ifs with h
  · subst h
    simp [stdE_apply]
  · simp [Ne.symm h]

/-- **The standard module of `gl_p` is a unitary highest weight module** of highest weight `(1, 0, …, 0)`. -/
theorem isUnitaryHW_std (i₀ : n) (h₀ : ∀ j, i₀ ≤ j) :
    IsUnitaryHW (stdE (n := n)) (EuclideanSpace.single i₀ (1 : ℂ)) (fun k => if k = i₀ then 1 else 0) where
  gl := by
    intro a b c d
    rw [stdE_mul, stdE_mul]
  adj := by
    intro i j x y
    rw [stdE_apply, stdE_apply, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]
    simp [mul_comm]
  ne_zero := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℂ n => x i₀) h
    simp at h1
  weight := by
    intro k
    rw [stdE_apply]
    by_cases hk : k = i₀
    · subst hk
      simp
    · simp [hk]
  raise := by
    intro i j hij
    have hj : j ≠ i₀ := fun h => absurd (h ▸ hij) (not_lt.2 (h₀ i))
    rw [stdE_apply]
    simp [hj]
  cyclic := by
    intro W hv hW
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h1 := hW i i₀ _ hv
    rw [stdE_apply] at h1
    simpa using h1

/-- The flip of `V ⊗ V` has the eigenvalue `1`. -/
theorem std_hasEigenvalue_plus (i₀ : n) (h₀ : ∀ j, i₀ ≤ j) : (act (of (stdE (n := n)))ᵀ).HasEigenvalue 1 := by
  have h := hasEigenvalue_plus (isUnitaryHW_std i₀ h₀) i₀ (fun j hj => absurd hj (not_lt.2 (h₀ j)))
  simpa [ell, rank_eq_one h₀] using h

/-- `act 𝔸` on `V ⊗ V*` has the eigenvalue `p`. -/
theorem std_hasEigenvalue_minus (i₀ : n) (h₀ : ∀ j, i₀ ≤ j) :
    (act (of (stdE (n := n)))).HasEigenvalue (Fintype.card n) := by
  have h := hasEigenvalue_minus (isUnitaryHW_std i₀ h₀) i₀ (fun j hj => by simp [hj.ne'])
  simpa [ell, rank_eq_one h₀] using h

end TheoryLayer.Proofs.DiscreteSeries.Pieri
