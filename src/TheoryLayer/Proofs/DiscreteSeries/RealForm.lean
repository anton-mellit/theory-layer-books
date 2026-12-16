import Mathlib
import TheoryLayer.Drafts.DiscreteSeries
import TheoryLayer.Proofs.LieAlgebra

/-!
# Proof: `U(p,q)` is a closed group of matrices and a real form

Untrusted proof code for the first claim `UnitaryPQIsRealForm` of the book `TheoryLayer.Drafts.DiscreteSeries`. It
holds for every proof of the claims the book assumes.

After transport to Mathlib's matrices (`toMatrix`), `J = toMatrix (signMatrix N p q)` is a self-adjoint involution
(`star J = J`, `J * J = 1`), and `U(p,q)` is the set of `g` with `g* J g = J`.

* `mem_unitaryPQ_iff`: `g ∈ U(p,q)` iff `star g * J * g = J`;
* `lieAlgebra_unitaryPQ_iff`: `X` is in the Lie algebra of `U(p,q)` iff `X* J + J X = 0`;
* the group, real form and closedness properties then follow by matrix algebra.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.UnitaryGroup (conj adjoint matrixSpace)
open TheoryLayer.LieAlgebra (imag add smul lieAlgebra)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm zeroMatrix)
open TheoryLayer.DiscreteSeries (Idx signMatrix unitaryPQ)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product
  toMatrix_adjoint toMatrix_identity)
open TheoryLayer.Proofs.LieAlgebra (expCurve expCurve_zero expCurve_add hasDerivAt_expCurve_zero expCurve_mul_neg
  eq_expCurve star_expCurve exp_eq_expCurve toMatrix_add toMatrix_smul complexHom_imag ofMatrix toMatrix_ofMatrix
  toMathlib_matrixSpace)
open TheoryLayer.Proofs.Topology1 (toMathlib isClosed_iff)

set_option linter.unusedSectionVars false

/-! ## Mathlib: the group of a self-adjoint involution -/

section Mathlib

open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {J : Matrix I I ℂ}


/-- Conjugation by an involution commutes with the exponential. -/
theorem expCurve_conj (hJJ : J * J = 1) (Y : Matrix I I ℂ) (t : ℝ) :
    J * expCurve Y t * J = expCurve (J * Y * J) t := by
  have hd : HasDerivAt (fun t => J * expCurve Y t * J) (J * Y * J) 0 :=
    ((hasDerivAt_expCurve_zero Y).const_mul J).mul_const J
  have h := eq_expCurve (c := fun t => J * expCurve Y t * J) (X := J * Y * J)
    (by simp only [expCurve_zero, mul_one, hJJ])
    (fun s t => by
      simp only [expCurve_add]
      simp only [← mul_assoc]
      rw [mul_assoc (J * expCurve Y s) J J, hJJ, mul_one])
    hd
  exact congrFun h t

/-- **The Lie algebra of `{g | g* J g = J}`**: `exp(t X)` lies in it for all `t` iff `X* J + J X = 0`. -/
theorem expCurve_mem_iff (hJJ : J * J = 1) (X : Matrix I I ℂ) :
    (∀ t, star (expCurve X t) * J * expCurve X t = J) ↔ star X * J + J * X = 0 := by
  constructor
  · intro h
    have hs : HasDerivAt (fun t => star (expCurve X t)) (star X) 0 := by
      have := hasDerivAt_expCurve_zero (star X)
      have e : (fun t => star (expCurve X t)) = expCurve (star X) := funext fun t => star_expCurve X t
      rw [e]; exact this
    have h1 : HasDerivAt (fun t => star (expCurve X t) * J * expCurve X t)
        (star X * J * expCurve X 0 + star (expCurve X 0) * J * X) 0 :=
      (hs.mul_const J).mul (hasDerivAt_expCurve_zero X)
    rw [expCurve_zero, star_one, mul_one, one_mul] at h1
    have h2 : (fun t => star (expCurve X t) * J * expCurve X t) = fun _ => J := funext h
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const 0 J)
  · intro h t
    have hX : star X = J * (-X) * J := by
      have e : star X * J * J = -(J * X) * J := by rw [eq_neg_of_add_eq_zero_left h]
      rw [mul_assoc, hJJ, mul_one] at e
      rw [e, Matrix.mul_neg, Matrix.neg_mul]
    rw [star_expCurve, hX, ← expCurve_conj hJJ]
    have e := expCurve_mul_neg (-X) t
    rw [neg_neg] at e
    calc J * expCurve (-X) t * J * J * expCurve X t = J * (expCurve (-X) t * expCurve X t) := by
          rw [mul_assoc (J * expCurve (-X) t) J J, hJJ, mul_one, mul_assoc]
      _ = J := by rw [e, mul_one]

/-- The Lie algebra is the set of fixed points of the involution `X ↦ −J X* J`. -/
theorem lie_iff (hJJ : J * J = 1) (X : Matrix I I ℂ) :
    star X * J + J * X = 0 ↔ -(J * star X * J) = X := by
  constructor
  · intro h
    have e := congrArg (fun Y => J * Y) h
    simp only [mul_add, mul_zero] at e
    rw [← mul_assoc J J X, hJJ, one_mul, ← mul_assoc] at e
    rw [← eq_neg_of_add_eq_zero_right e]
  · intro h
    have e : J * X = -(star X * J) := by
      conv_lhs => rw [← h]
      rw [Matrix.mul_neg, ← mul_assoc, ← mul_assoc, hJJ, one_mul]
    rw [e, add_neg_cancel]

theorem mul_mem_aux {G H : Matrix I I ℂ} (hG : star G * J * G = J) (hH : star H * J * H = J) :
    star (G * H) * J * (G * H) = J := by
  rw [star_mul, show star H * star G * J * (G * H) = star H * (star G * J * G) * H by simp only [mul_assoc], hG, hH]

theorem inv_mem_aux (hJs : star J = J) (hJJ : J * J = 1) {G : Matrix I I ℂ} (hG : star G * J * G = J) :
    star (J * star G * J) * J * (J * star G * J) = J ∧ G * (J * star G * J) = 1 ∧ (J * star G * J) * G = 1 := by
  have h1 : (J * star G * J) * G = 1 := by
    rw [show J * star G * J * G = J * (star G * J * G) by simp only [mul_assoc], hG, hJJ]
  have h2 : G * (J * star G * J) = 1 := mul_eq_one_comm.1 h1
  have h3 : G * J * star G = J := by
    calc G * J * star G = G * (J * star G * J) * J := by
          rw [show G * (J * star G * J) * J = G * J * star G * (J * J) by simp only [mul_assoc], hJJ, mul_one]
      _ = J := by rw [h2, one_mul]
  refine ⟨?_, h2, h1⟩
  have hs : star (J * star G * J) = J * G * J := by rw [star_mul, star_mul, hJs, star_star, mul_assoc]
  rw [hs, show J * G * J * J * (J * star G * J) = J * (G * (J * J) * J * star G) * J by simp only [mul_assoc],
    hJJ, mul_one, h3, hJJ, one_mul]

/-- The involution `X ↦ −J X* J`. -/
def theta (J X : Matrix I I ℂ) : Matrix I I ℂ := -(J * star X * J)

theorem theta_add (X Y : Matrix I I ℂ) : theta J (X + Y) = theta J X + theta J Y := by
  simp only [theta, star_add, Matrix.mul_add, Matrix.add_mul, neg_add]

theorem theta_smul (c : ℂ) (X : Matrix I I ℂ) : theta J (c • X) = star c • theta J X := by
  simp only [theta, star_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

theorem theta_sub (X Y : Matrix I I ℂ) : theta J (X - Y) = theta J X - theta J Y := by
  simp only [theta, star_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem theta_theta (hJs : star J = J) (hJJ : J * J = 1) (X : Matrix I I ℂ) : theta J (theta J X) = X := by
  simp only [theta, star_neg, star_mul, star_star, hJs, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [← mul_assoc J J, hJJ, one_mul, mul_assoc, hJJ, mul_one]

/-- Every matrix is `A + i B` with `θ A = A` and `θ B = B`. -/
theorem decomp (hJs : star J = J) (hJJ : J * J = 1) (Z : Matrix I I ℂ) :
    theta J ((1 / 2 : ℂ) • (Z + theta J Z)) = (1 / 2 : ℂ) • (Z + theta J Z) ∧
    theta J ((-(Complex.I / 2)) • (Z - theta J Z)) = (-(Complex.I / 2)) • (Z - theta J Z) ∧
    Z = (1 / 2 : ℂ) • (Z + theta J Z) + Complex.I • ((-(Complex.I / 2)) • (Z - theta J Z)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [theta_smul, theta_add, theta_theta hJs hJJ, add_comm (theta J Z)]
    congr 1
    simp
  · rw [theta_smul, theta_sub, theta_theta hJs hJJ, ← neg_sub Z, smul_neg, ← neg_smul]
    congr 1
    simp; ring
  · rw [smul_smul, smul_add, smul_sub, show Complex.I * -(Complex.I / 2) = 1 / 2 by
      rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; norm_num, add_add_sub_cancel, ← add_smul]
    norm_num

/-- `A + i B = 0` with `θ A = A` and `θ B = B` only for `A = B = 0`. -/
theorem decomp_unique {A B : Matrix I I ℂ} (hA : theta J A = A) (hB : theta J B = B)
    (h : A + Complex.I • B = 0) : A = 0 ∧ B = 0 := by
  have hA' : A = -(Complex.I • B) := eq_neg_of_add_eq_zero_left h
  have e : Complex.I • B = -(Complex.I • B) := by
    calc Complex.I • B = star (-Complex.I) • theta J B := by rw [hB]; simp
      _ = theta J (-(Complex.I • B)) := by rw [← neg_smul, theta_smul]
      _ = -(Complex.I • B) := by rw [← hA', hA]
  have e2 : Complex.I • B = 0 := by
    have := add_eq_zero_iff_eq_neg.2 e
    rwa [← two_smul ℂ, smul_eq_zero, or_iff_right two_ne_zero] at this
  have hB0 : B = 0 := (smul_eq_zero.1 e2).resolve_left Complex.I_ne_zero
  refine ⟨?_, hB0⟩
  rw [hA', e2, neg_zero]

end Mathlib

/-! ## The sign matrix -/

section Sign

variable (N : NumberSystem) (p q : N.Z)

/-- `J` as a matrix of Mathlib. -/
noncomputable abbrev signM : Matrix (Idx N p q) (Idx N p q) ℂ := toMatrix N (signMatrix N p q)

open Classical in
theorem signM_apply (r s : Idx N p q) :
    signM N p q r s = if r = s then (if TheoryLayer.Numbers.Order.lt r.val p ∨ r.val = p then 1 else -1) else 0 := by
  show complexHom N (signMatrix N p q r s) = _
  unfold signMatrix
  split_ifs <;> simp [Fields.one_def, Fields.neg_def, Fields.zero_def]

theorem star_signM : star (signM N p q) = signM N p q := by
  ext r s
  rw [Matrix.star_apply, signM_apply, signM_apply]
  by_cases h : r = s
  · subst h; split_ifs <;> simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

theorem signM_mul_self [Fintype (Idx N p q)] [DecidableEq (Idx N p q)] : signM N p q * signM N p q = 1 := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [signM_apply, signM_apply, Matrix.one_apply, ite_eq_left rfl]
    by_cases h : r = s
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; split_ifs <;> norm_num
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · intro k _ hk
    rw [signM_apply, ite_eq_right (Ne.symm hk), zero_mul]
  · intro h; exact absurd (Finset.mem_univ r) h

end Sign

/-! ## `U(p,q)` in terms of Mathlib -/

section Transport

variable [TheoryLayer.Sets.Claims] [TheoryLayer.FunctionsOnGroups.Claims] [TheoryLayer.HighestWeight.Claims]
variable {N : NumberSystem} {p q : N.Z} [TheoryLayer.Sets.Finite (TheoryLayer.HighestWeight.Index N (Arithmetic.add p q))]
  [Fintype (Idx N p q)] [DecidableEq (Idx N p q)]

/-- **`g ∈ U(p,q)` in terms of Mathlib**: `g* J g = J`. -/
theorem mem_unitaryPQ_iff (g : Idx N p q → Idx N p q → N.C) :
    unitaryPQ N p q g ↔ star (toMatrix N g) * signM N p q * toMatrix N g = signM N p q := by
  show product (adjoint g) (product (signMatrix N p q) g) = signMatrix N p q ↔ _
  rw [← (toMatrix_injective N).eq_iff, toMatrix_product, toMatrix_product, toMatrix_adjoint, mul_assoc]

/-- **The Lie algebra of `U(p,q)` in terms of Mathlib**: `X* J + J X = 0`. -/
theorem lieAlgebra_unitaryPQ_iff (X : Idx N p q → Idx N p q → N.C) :
    lieAlgebra (unitaryPQ N p q) X ↔
      star (toMatrix N X) * signM N p q + signM N p q * toMatrix N X = 0 := by
  rw [← expCurve_mem_iff (signM_mul_self N p q)]
  show (∀ t, unitaryPQ N p q (TheoryLayer.LieAlgebra.exp X t)) ↔ _
  simp_rw [mem_unitaryPQ_iff, exp_eq_expCurve]
  constructor
  · intro h x
    have := h ((realEquiv N.R).symm x)
    rwa [OrderRingIso.apply_symm_apply] at this
  · intro h t
    exact h _

end Transport

theorem toMatrix_zeroMatrix {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Claims]
    [TheoryLayer.FunctionsOnGroups.Claims] [TheoryLayer.Sets.Finite I] :
    toMatrix N (zeroMatrix N I) = 0 := by
  ext i j
  rw [toMatrix_apply]
  show complexHom N Arithmetic.zero = 0
  rw [Fields.zero_def, map_zero]

/-! ## The first claim -/

/-- **`U(p,q)` is a closed group of matrices and a real form**, for every proof of the claims the book assumes. -/
theorem unitaryPQIsRealForm [TheoryLayer.Sets.Claims] [TheoryLayer.FunctionsOnGroups.Claims]
    [TheoryLayer.HighestWeight.Claims] : TheoryLayer.DiscreteSeries.UnitaryPQIsRealForm := by
  intro N p q _
  classical
  have := finite_of_finite (Idx N p q)
  let := Fintype.ofFinite (Idx N p q)
  have hJs := star_signM N p q
  have hJJ := signM_mul_self N p q
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryPQ_iff, toMatrix_identity, star_one, mul_one, one_mul]
  · intro g h hg hh
    rw [mem_unitaryPQ_iff] at hg hh ⊢
    rw [toMatrix_product]
    exact mul_mem_aux hg hh
  · intro g hg
    rw [mem_unitaryPQ_iff] at hg
    obtain ⟨h1, h2, h3⟩ := inv_mem_aux hJs hJJ hg
    refine ⟨ofMatrix N (signM N p q * star (toMatrix N g) * signM N p q), ?_, ?_, ?_⟩
    · rw [mem_unitaryPQ_iff, toMatrix_ofMatrix]; exact h1
    · apply toMatrix_injective N
      rw [toMatrix_product, toMatrix_ofMatrix, toMatrix_identity]; exact h2
    · apply toMatrix_injective N
      rw [toMatrix_product, toMatrix_ofMatrix, toMatrix_identity]; exact h3
  · intro Z
    obtain ⟨hA, hB, hZ⟩ := decomp hJs hJJ (toMatrix N Z)
    refine ⟨ofMatrix N ((1 / 2 : ℂ) • (toMatrix N Z + theta (signM N p q) (toMatrix N Z))),
      ofMatrix N ((-(Complex.I / 2)) • (toMatrix N Z - theta (signM N p q) (toMatrix N Z))), ?_, ?_, ?_⟩
    · rw [lieAlgebra_unitaryPQ_iff, lie_iff hJJ, toMatrix_ofMatrix]; exact hA
    · rw [lieAlgebra_unitaryPQ_iff, lie_iff hJJ, toMatrix_ofMatrix]; exact hB
    · apply toMatrix_injective N
      rw [toMatrix_add, toMatrix_smul, complexHom_imag, toMatrix_ofMatrix, toMatrix_ofMatrix]
      exact hZ
  · intro A B hA hB h
    rw [lieAlgebra_unitaryPQ_iff, lie_iff hJJ] at hA hB
    have h' := congrArg (toMatrix N) h
    rw [toMatrix_add, toMatrix_smul, complexHom_imag, toMatrix_zeroMatrix] at h'
    obtain ⟨hA0, hB0⟩ := decomp_unique (J := signM N p q) hA hB h'
    constructor
    · apply toMatrix_injective N; rw [hA0, toMatrix_zeroMatrix]
    · apply toMatrix_injective N; rw [hB0, toMatrix_zeroMatrix]
  · show @TheoryLayer.Topology.IsClosed _ (matrixSpace N (Idx N p q)) (unitaryPQ N p q)
    rw [@isClosed_iff _ (matrixSpace N (Idx N p q)), toMathlib_matrixSpace]
    have hset : {x | unitaryPQ N p q x} =
        toMatrix N ⁻¹' {G : Matrix (Idx N p q) (Idx N p q) ℂ | star G * signM N p q * G = signM N p q} := by
      ext g
      exact mem_unitaryPQ_iff g
    rw [hset]
    let : _root_.TopologicalSpace (Idx N p q → Idx N p q → N.C) :=
      TopologicalSpace.induced (toMatrix N) inferInstance
    refine IsClosed.preimage continuous_induced_dom (isClosed_eq ?_ continuous_const)
    exact ((continuous_star.matrix_mul continuous_const).matrix_mul continuous_id)

end TheoryLayer.Proofs.DiscreteSeries
