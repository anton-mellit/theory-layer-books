import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Crossing

/-!
# Transposing polynomials in a matrix with non-commuting entries

Untrusted proof code. Pure algebra.

Let `A`, `B` be square matrices over a `ℂ`-algebra `R`, not necessarily commutative, and suppose that for some
`κ ∈ ℂ` and scalars `t_m ∈ ℂ`

  `(A^{m+1})ᵀ = (B + κ) (A^m)ᵀ − t_m`   for all `m`.

(This is the crossing identity of `Crossing.lean` for `A = 𝔸`, `B = 𝔸ᵀ`, `κ = p`, when the traces `tr 𝔸^m = t_m` are
scalars; and also for `A = 𝔸ᵀ`, `B = 𝔸`, `κ = −p`, `t_m = −tr (𝔸ᵀ)^m`.) Then the transpose of a polynomial in `A` is
a polynomial in `B`:

* `transPoly κ t m` is the polynomial `P_m` with `P_0 = 1`, `P_{m+1} = (X + κ) P_m − t_m`, so that
  `(A^m)ᵀ = P_m(B)`; it is monic of degree `m`, and if `t_0 = κ` then `P_1 = X` and the coefficient of `X^m` in
  `P_{m+1}` is `m κ`.
* `transMap κ t` is the linear map `L : ℂ[X] → ℂ[X]` with `L(X^m) = P_m`; `transTr t` is the linear functional `τ`
  with `τ(X^m) = t_m`. They satisfy `L(X φ) = (X + κ) L(φ) − τ(φ)` (`transMap_X_mul`) and
  `φ(A)ᵀ = (Lφ)(B)` (`transpose_aeval_eq`).
* `L` maps a monic polynomial of degree `s` to a monic polynomial of degree `s` (`transMap_monic`,
  `natDegree_transMap`), and if `t_0 = κ` it changes the coefficient of `X^{s−1}` by `(s − 1) κ`
  (`nextCoeff_transMap`).
* `L` maps divided differences to divided differences (`transMap_divDiff`): if `(z − X) q = c(z) − c` then
  `(z − κ − X) L(q) = (Lc)(z − κ) − Lc`. Indeed, applying `L` to the first equation gives
  `(z − κ − X) L(q) = c(z) − τ(q) − Lc`, and evaluating at `X = z − κ` shows `c(z) − τ(q) = (Lc)(z − κ)`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial

section TransMap

variable (κ : ℂ) (t : ℕ → ℂ)

/-- `P_0 = 1`, `P_{m+1} = (X + κ) P_m − t_m`. -/
def transPoly : ℕ → ℂ[X]
  | 0 => 1
  | m + 1 => (X + C κ) * transPoly m - C (t m)

/-- The linear functional `τ` on polynomials with `τ(X^m) = t_m`. -/
def transTr : ℂ[X] →ₗ[ℂ] ℂ := (Polynomial.basisMonomials ℂ).constr ℂ t

/-- The linear map `L` on polynomials with `L(X^m) = P_m`. -/
def transMap : ℂ[X] →ₗ[ℂ] ℂ[X] := (Polynomial.basisMonomials ℂ).constr ℂ (transPoly κ t)

theorem transPoly_zero : transPoly κ t 0 = 1 := rfl

theorem transPoly_succ (m : ℕ) : transPoly κ t (m + 1) = (X + C κ) * transPoly κ t m - C (t m) := rfl

theorem transTr_monomial (m : ℕ) (c : ℂ) : transTr t (monomial m c) = c * t m := by
  have h : monomial m c = c • (Polynomial.basisMonomials ℂ) m := by
    rw [Polynomial.coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, transTr, Module.Basis.constr_basis, smul_eq_mul]

theorem transMap_monomial (m : ℕ) (c : ℂ) : transMap κ t (monomial m c) = c • transPoly κ t m := by
  have h : monomial m c = c • (Polynomial.basisMonomials ℂ) m := by
    rw [Polynomial.coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, transMap, Module.Basis.constr_basis]

theorem transMap_C (c : ℂ) : transMap κ t (C c) = C c := by
  rw [← monomial_zero_left, transMap_monomial, transPoly_zero, smul_eq_C_mul, mul_one, monomial_zero_left]

/-- `L(X φ) = (X + κ) L(φ) − τ(φ)`. -/
theorem transMap_X_mul (φ : ℂ[X]) :
    transMap κ t (X * φ) = (X + C κ) * transMap κ t φ - C (transTr t φ) := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq, mul_add, C_add]; ring
  | monomial m c =>
    rw [X_mul_monomial, transMap_monomial, transMap_monomial, transTr_monomial, transPoly_succ, smul_eq_C_mul,
      smul_eq_C_mul, C_mul]
    ring

theorem transMap_C_mul (c : ℂ) (φ : ℂ[X]) : transMap κ t (C c * φ) = C c * transMap κ t φ := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

/-- **Transposing polynomials.** If `(A^{m+1})ᵀ = (B + κ) (A^m)ᵀ − t_m` for all `m`, then `φ(A)ᵀ = (Lφ)(B)`. -/
theorem transpose_aeval_eq {n : Type} [Fintype n] [DecidableEq n] {R : Type} [Ring R] [Algebra ℂ R]
    (A B : Matrix n n R)
    (hAB : ∀ m, (A ^ (m + 1))ᵀ = (B + κ • (1 : Matrix n n R)) * (A ^ m)ᵀ - t m • (1 : Matrix n n R))
    (φ : ℂ[X]) : (aeval A φ)ᵀ = aeval B (transMap κ t φ) := by
  have hpow : ∀ m, (A ^ m)ᵀ = aeval B (transPoly κ t m) := by
    intro m
    induction m with
    | zero => simp [transPoly_zero]
    | succ m ih =>
      rw [hAB, ih, transPoly_succ]
      simp only [map_sub, map_mul, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, Matrix.transpose_add, hp, hq]
  | monomial m c =>
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.transpose_smul, hpow, transMap_monomial, map_smul]

theorem natDegree_transPoly_le (m : ℕ) : (transPoly κ t m).natDegree ≤ m := by
  induction m with
  | zero => simp [transPoly_zero]
  | succ m ih =>
    rw [transPoly_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_add_C]
    omega

theorem coeff_transPoly_self (m : ℕ) : (transPoly κ t m).coeff m = 1 := by
  induction m with
  | zero => simp [transPoly_zero]
  | succ m ih =>
    have h0 : (transPoly κ t m).coeff (m + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_transPoly_le κ t m))
    rw [transPoly_succ, coeff_sub, add_mul, coeff_add, coeff_X_mul, coeff_C_mul, ih, h0, coeff_C_succ]
    ring

/-- If `t_0 = κ`, the coefficient of `X^m` in `P_{m+1}` is `m κ`. -/
theorem coeff_transPoly_succ (ht : t 0 = κ) (m : ℕ) : (transPoly κ t (m + 1)).coeff m = m * κ := by
  induction m with
  | zero => simp [transPoly_succ, transPoly_zero, ht]
  | succ m ih =>
    rw [transPoly_succ, coeff_sub, add_mul, coeff_add, coeff_X_mul, coeff_C_mul, ih, coeff_transPoly_self,
      coeff_C_succ]
    push_cast
    ring

theorem transMap_eq_sum (φ : ℂ[X]) :
    transMap κ t φ = ∑ m ∈ Finset.range (φ.natDegree + 1), φ.coeff m • transPoly κ t m := by
  conv_lhs => rw [φ.as_sum_range]
  simp only [map_sum, transMap_monomial]

theorem natDegree_transMap_le (φ : ℂ[X]) : (transMap κ t φ).natDegree ≤ φ.natDegree := by
  rw [transMap_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_transPoly_le κ t m).trans ?_)
  have := Finset.mem_range.1 hm
  omega

theorem coeff_transMap_natDegree (φ : ℂ[X]) : (transMap κ t φ).coeff φ.natDegree = φ.leadingCoeff := by
  rw [transMap_eq_sum, finsetSum_coeff, Finset.sum_eq_single φ.natDegree]
  · rw [coeff_smul, coeff_transPoly_self, smul_eq_mul, mul_one, leadingCoeff]
  · intro m hm hne
    have h1 := Finset.mem_range.1 hm
    have h2 : (transPoly κ t m).coeff φ.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_transPoly_le κ t m) (by omega))
    rw [coeff_smul, h2, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

/-- `L` maps monic polynomials to monic polynomials. -/
theorem transMap_monic {φ : ℂ[X]} (hφ : φ.Monic) : (transMap κ t φ).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_transMap_le κ t φ)
    (by rw [coeff_transMap_natDegree, hφ.leadingCoeff])

/-- `L` preserves the degree of monic polynomials. -/
theorem natDegree_transMap {φ : ℂ[X]} (hφ : φ.Monic) : (transMap κ t φ).natDegree = φ.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_transMap_le κ t φ)
    (by rw [coeff_transMap_natDegree, hφ.leadingCoeff]; exact one_ne_zero)

/-- If `t_0 = κ`, then `L` changes the second coefficient of a monic polynomial of degree `s ≥ 1` by `(s − 1) κ`. -/
theorem nextCoeff_transMap (ht : t 0 = κ) {φ : ℂ[X]} (hφ : φ.Monic) {s : ℕ} (hs : φ.natDegree = s + 1) :
    (transMap κ t φ).nextCoeff = φ.nextCoeff + s * κ := by
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_transMap κ t hφ, hs]; omega),
    nextCoeff_of_natDegree_pos (by rw [hs]; omega), natDegree_transMap κ t hφ, hs, Nat.add_sub_cancel,
    transMap_eq_sum, hs, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : ∑ m ∈ Finset.range s, (φ.coeff m • transPoly κ t m).coeff s = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := Finset.mem_range.1 hm
    have h2 : (transPoly κ t m).coeff s = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_transPoly_le κ t m) h1)
    rw [coeff_smul, h2, smul_zero]
  have h1 : φ.coeff (s + 1) = 1 := by
    rw [← hs]
    exact hφ.leadingCoeff
  rw [h0, coeff_smul, coeff_smul, coeff_transPoly_self, coeff_transPoly_succ κ t ht, h1]
  simp

/-- **`L` maps divided differences to divided differences**: `L(divDiff c z) = divDiff (Lc) (z − κ)`. -/
theorem transMap_divDiff (c : ℂ[X]) (z : ℂ) :
    transMap κ t (Crossing.divDiff c z) = Crossing.divDiff (transMap κ t c) (z - κ) := by
  set q := Crossing.divDiff c z with hq
  have h1 := congrArg (transMap κ t) (Crossing.divDiff_spec c z)
  rw [sub_mul, map_sub, map_sub, transMap_C_mul, transMap_X_mul, transMap_C] at h1
  -- `(z − κ − X) L(q) = c(z) − τ(q) − Lc`
  have h2 : (C (z - κ) - X) * transMap κ t q = C (c.eval z - transTr t q) - transMap κ t c := by
    rw [C_sub, C_sub]
    linear_combination h1
  have h3 := congrArg (eval (z - κ)) h2
  simp only [eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul] at h3
  have h4 : c.eval z - transTr t q = (transMap κ t c).eval (z - κ) := by linear_combination -h3
  rw [h4, ← Crossing.divDiff_spec] at h2
  have hne : C (z - κ) - X ≠ (0 : ℂ[X]) := by
    intro h
    exact X_sub_C_ne_zero (z - κ) (by linear_combination -h)
  exact mul_left_cancel₀ hne h2

end TransMap

end TheoryLayer.Proofs.DiscreteSeries.Pieri
