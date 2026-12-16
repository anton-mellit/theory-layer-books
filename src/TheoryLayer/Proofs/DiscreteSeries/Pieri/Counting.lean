import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Spectrum
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Transposition

/-!
# The spectra of `act 𝔸ᵀ` and `act 𝔸` determine each other

Untrusted proof code. Pure linear algebra.

Let `(M, E, v, a)` be a unitary highest weight module of `gl_p` (`IsUnitaryHW`), `𝔸 = (E_ij)`. Let `S⁺` be the set of
eigenvalues of `act 𝔸ᵀ` on `n → M` and `S⁻` the set of eigenvalues of `act 𝔸` (`eigs`), and
`c⁺ = Π_{λ ∈ S⁺} (X − λ)`, `c⁻ = Π_{μ ∈ S⁻} (X − μ)` (`specPoly`). Both operators are self-adjoint, so
`c⁺(𝔸ᵀ) = 0` and `c⁻(𝔸) = 0` (`aeval_transpose_specPoly`, `aeval_specPoly`), and `c⁺` (resp. `c⁻`) divides every
polynomial annihilating `𝔸ᵀ` (resp. `𝔸`) (`specPoly_dvd`).

The traces `tr 𝔸^m` and `tr (𝔸ᵀ)^m` are scalars `t_m`, `t'_m` (Schur's lemma, `trPow`, `trPowT`), and the crossing
identities of `Crossing.lean` read `(𝔸^{m+1})ᵀ = (𝔸ᵀ + p)(𝔸^m)ᵀ − t_m` and
`((𝔸ᵀ)^{m+1})ᵀ = (𝔸 − p)((𝔸ᵀ)^m)ᵀ + t'_m`. By `Transposition.lean` there are linear maps `L⁺, L⁻` of `ℂ[X]`
(`Lplus`, `Lminus`) preserving monic polynomials and their degrees with

  `φ(𝔸)ᵀ = (L⁺φ)(𝔸ᵀ)`,   `ψ(𝔸ᵀ)ᵀ = (L⁻ψ)(𝔸)`.

Hence `(L⁺c⁻)(𝔸ᵀ) = 0`, so `c⁺ ∣ L⁺c⁻` and `|S⁺| ≤ |S⁻|`; in the same way `c⁻ ∣ L⁻c⁺` and `|S⁻| ≤ |S⁺|`. Therefore

* `card_eigs_eq`: `|S⁺| = |S⁻|`;
* `Lplus_specPoly`: `L⁺c⁻ = c⁺`;
* `sum_eigs`: comparing the coefficients of `X^{s−1}`, `s = |S⁻|`:
  `Σ_{μ ∈ S⁻} μ + p = Σ_{λ ∈ S⁺} λ + s p` (for `p ≥ 1`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial
open scoped InnerProductSpace

section Eigs

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The finite set of eigenvalues of an endomorphism of a finite-dimensional space. -/
def eigs (T : Module.End ℂ V) : Finset ℂ := (Module.End.finite_hasEigenvalue T).toFinset

theorem mem_eigs {T : Module.End ℂ V} {z : ℂ} : z ∈ eigs T ↔ T.HasEigenvalue z := by
  simp [eigs]

/-- The product of `X − λ` over the eigenvalues `λ`. -/
def specPoly (T : Module.End ℂ V) : ℂ[X] := ∏ z ∈ eigs T, (X - C z)

theorem specPoly_monic (T : Module.End ℂ V) : (specPoly T).Monic :=
  monic_prod_X_sub_C _ _

theorem natDegree_specPoly (T : Module.End ℂ V) : (specPoly T).natDegree = (eigs T).card :=
  natDegree_finsetProd_X_sub_C_eq_card _ _

omit [FiniteDimensional ℂ V] in
/-- An eigenvalue of `T` is a root of every polynomial annihilating `T`. -/
theorem isRoot_of_aeval_eq_zero {T : Module.End ℂ V} {q : ℂ[X]} (hq : aeval T q = 0) {z : ℂ}
    (hz : T.HasEigenvalue z) : q.IsRoot z := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := q) hx
  rw [hq, LinearMap.zero_apply] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right hx.2

/-- `specPoly T` divides every polynomial annihilating `T`. -/
theorem specPoly_dvd {T : Module.End ℂ V} {q : ℂ[X]} (hq : aeval T q = 0) : specPoly T ∣ q := by
  refine Finset.prod_dvd_of_coprime ?_ fun z hz => dvd_iff_isRoot.2 (isRoot_of_aeval_eq_zero hq (mem_eigs.1 hz))
  intro z _ z' _ hzz'
  exact pairwise_coprime_X_sub_C (K := ℂ) (s := id) Function.injective_id hzz'

end Eigs

section Counting

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

omit [LinearOrder n] in
theorem IsHerm.aeval_specPoly {T : Module.End ℂ (n → M)} (hT : IsHerm T) : aeval T (specPoly T) = 0 := by
  refine hT.aeval_eq_zero _ fun z hz => ?_
  rw [IsRoot, specPoly, eval_prod]
  exact Finset.prod_eq_zero (mem_eigs.2 hz) (by simp)

omit [FiniteDimensional ℂ M] in
/-- A polynomial identity for `X` is one for `act X`. -/
theorem aeval_act_eq_zero {X : Matrix n n (Module.End ℂ M)} {q : ℂ[X]} (hq : aeval X q = 0) :
    aeval (act X) q = 0 := by
  have h1 := Polynomial.aeval_algHom_apply (act (n := n) (M := M)).toAlgHom X q
  rw [hq, map_zero] at h1
  exact h1

/-- `c⁺(𝔸ᵀ) = 0`. -/
theorem aeval_transpose_specPoly (h : IsUnitaryHW E v a) :
    aeval (of E)ᵀ (specPoly (act (of E)ᵀ)) = 0 :=
  aeval_eq_zero_of_act (isHerm_act_transpose h).aeval_specPoly

/-- `c⁻(𝔸) = 0`. -/
theorem aeval_specPoly (h : IsUnitaryHW E v a) : aeval (of E) (specPoly (act (of E))) = 0 :=
  aeval_eq_zero_of_act (isHerm_act h).aeval_specPoly

/-- The scalar `t_m` with `tr 𝔸^m = t_m`. -/
def trPow (h : IsUnitaryHW E v a) (m : ℕ) : ℂ := (h.trace_aeval_scalar (X ^ m)).choose

/-- The scalar `t'_m` with `tr (𝔸ᵀ)^m = t'_m`. -/
def trPowT (h : IsUnitaryHW E v a) (m : ℕ) : ℂ := (h.trace_aeval_transpose_scalar (X ^ m)).choose

omit [FiniteDimensional ℂ M] in
theorem trPow_spec (h : IsUnitaryHW E v a) (m : ℕ) : trace (of E ^ m) = trPow h m • (1 : Module.End ℂ M) := by
  have h2 : of E ^ m = aeval (of E) (X ^ m : ℂ[X]) := by rw [map_pow, aeval_X]
  rw [h2]
  exact (h.trace_aeval_scalar (X ^ m)).choose_spec

omit [FiniteDimensional ℂ M] in
theorem trPowT_spec (h : IsUnitaryHW E v a) (m : ℕ) :
    trace ((of E)ᵀ ^ m) = trPowT h m • (1 : Module.End ℂ M) := by
  have h2 : (of E)ᵀ ^ m = aeval (of E)ᵀ (X ^ m : ℂ[X]) := by rw [map_pow, aeval_X]
  rw [h2]
  exact (h.trace_aeval_transpose_scalar (X ^ m)).choose_spec

omit [Fintype n] [FiniteDimensional ℂ M] in
/-- Scalars of `End M` are determined by their value on `v ≠ 0`. -/
theorem IsUnitaryHW.smul_one_injective (h : IsUnitaryHW E v a) {c c' : ℂ}
    (hc : c • (1 : Module.End ℂ M) = c' • (1 : Module.End ℂ M)) : c = c' := by
  have h1 := congrArg (fun T : Module.End ℂ M => T v) hc
  simp only [LinearMap.smul_apply, Module.End.one_apply] at h1
  exact smul_left_injective ℂ h.ne_zero h1

omit [FiniteDimensional ℂ M] in
theorem trPow_zero (h : IsUnitaryHW E v a) : trPow h 0 = Fintype.card n := by
  apply h.smul_one_injective
  rw [← trPow_spec, pow_zero, Matrix.trace_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]

omit [FiniteDimensional ℂ M] in
theorem trPowT_zero (h : IsUnitaryHW E v a) : trPowT h 0 = Fintype.card n := by
  apply h.smul_one_injective
  rw [← trPowT_spec, pow_zero, Matrix.trace_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]

/-- The transposition map `L⁺`: `φ(𝔸)ᵀ = (L⁺φ)(𝔸ᵀ)`. -/
def Lplus (h : IsUnitaryHW E v a) : ℂ[X] →ₗ[ℂ] ℂ[X] := transMap (Fintype.card n) (trPow h)

/-- The transposition map `L⁻`: `ψ(𝔸ᵀ)ᵀ = (L⁻ψ)(𝔸)`. -/
def Lminus (h : IsUnitaryHW E v a) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  transMap (-(Fintype.card n : ℂ)) (fun m => -trPowT h m)

omit [Fintype n] [LinearOrder n] [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M] in
theorem scalar_smul_one [Fintype n] [DecidableEq n] [AddCommGroup M] [Module ℂ M] (c : ℂ) :
    scalar n (c • (1 : Module.End ℂ M)) = c • (1 : Matrix n n (Module.End ℂ M)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

omit [FiniteDimensional ℂ M] in
/-- **Transposing polynomials in `𝔸`**: `φ(𝔸)ᵀ = (L⁺φ)(𝔸ᵀ)`. -/
theorem transpose_aeval (h : IsUnitaryHW E v a) (φ : ℂ[X]) :
    (aeval (of E) φ)ᵀ = aeval (of E)ᵀ (Lplus h φ) := by
  refine transpose_aeval_eq _ _ (of E) (of E)ᵀ (fun m => ?_) φ
  rw [Crossing.transpose_pow_succ h.gl m, trPow_spec h, scalar_smul_one, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]

omit [FiniteDimensional ℂ M] in
/-- **Transposing polynomials in `𝔸ᵀ`**: `ψ(𝔸ᵀ)ᵀ = (L⁻ψ)(𝔸)`. -/
theorem transpose_aeval_transpose (h : IsUnitaryHW E v a) (ψ : ℂ[X]) :
    (aeval (of E)ᵀ ψ)ᵀ = aeval (of E) (Lminus h ψ) := by
  refine transpose_aeval_eq _ _ (of E)ᵀ (of E) (fun m => ?_) ψ
  have h1 := Crossing.transpose_mul_aeval_transpose h.gl (X ^ m)
  rw [map_pow, aeval_X, ← pow_succ', trPowT_spec h, scalar_smul_one, Nat.cast_smul_eq_nsmul] at h1
  rw [h1, neg_smul, neg_smul, Nat.cast_smul_eq_nsmul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- `c⁺ ∣ L⁺c⁻`. -/
theorem specPoly_transpose_dvd (h : IsUnitaryHW E v a) :
    specPoly (act (of E)ᵀ) ∣ Lplus h (specPoly (act (of E))) := by
  refine specPoly_dvd (aeval_act_eq_zero ?_)
  rw [← transpose_aeval, aeval_specPoly h, Matrix.transpose_zero]

/-- `c⁻ ∣ L⁻c⁺`. -/
theorem specPoly_dvd_transpose (h : IsUnitaryHW E v a) :
    specPoly (act (of E)) ∣ Lminus h (specPoly (act (of E)ᵀ)) := by
  refine specPoly_dvd (aeval_act_eq_zero ?_)
  rw [← transpose_aeval_transpose, aeval_transpose_specPoly h, Matrix.transpose_zero]

/-- **`act 𝔸ᵀ` and `act 𝔸` have the same number of eigenvalues.** -/
theorem card_eigs_eq (h : IsUnitaryHW E v a) : (eigs (act (of E)ᵀ)).card = (eigs (act (of E))).card := by
  have h1 := natDegree_le_of_dvd (specPoly_transpose_dvd h) (transMap_monic _ _ (specPoly_monic _)).ne_zero
  have h2 := natDegree_le_of_dvd (specPoly_dvd_transpose h) (transMap_monic _ _ (specPoly_monic _)).ne_zero
  rw [Lplus, natDegree_transMap _ _ (specPoly_monic _), natDegree_specPoly, natDegree_specPoly] at h1
  rw [Lminus, natDegree_transMap _ _ (specPoly_monic _), natDegree_specPoly, natDegree_specPoly] at h2
  exact le_antisymm h1 h2

/-- **`L⁺c⁻ = c⁺`.** -/
theorem Lplus_specPoly (h : IsUnitaryHW E v a) :
    Lplus h (specPoly (act (of E))) = specPoly (act (of E)ᵀ) := by
  refine eq_of_monic_of_dvd_of_natDegree_le (specPoly_monic _) (transMap_monic _ _ (specPoly_monic _))
    (specPoly_transpose_dvd h) ?_
  rw [Lplus, natDegree_transMap _ _ (specPoly_monic _), natDegree_specPoly, natDegree_specPoly, card_eigs_eq h]

/-- **The sum rule**: `Σ_{μ ∈ S⁻} μ + p = Σ_{λ ∈ S⁺} λ + |S⁻| p` when `p ≥ 1`. -/
theorem sum_eigs (h : IsUnitaryHW E v a) [Nonempty n] :
    ∑ z ∈ eigs (act (of E)), z + Fintype.card n =
      ∑ z ∈ eigs (act (of E)ᵀ), z + ((eigs (act (of E))).card : ℂ) * Fintype.card n := by
  have hnt : Nontrivial (n → M) := by
    have : Nontrivial M := ⟨⟨v, 0, h.ne_zero⟩⟩
    infer_instance
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (act (of E) : Module.End ℂ (n → M))
  have hpos : 0 < (eigs (act (of E))).card := Finset.card_pos.2 ⟨z, mem_eigs.2 hz⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have h1 := nextCoeff_transMap (Fintype.card n : ℂ) (trPow h) (trPow_zero h) (specPoly_monic (act (of E)))
    (s := s) (by rw [natDegree_specPoly, hs])
  have h2 := Lplus_specPoly h
  rw [Lplus] at h2
  rw [h2, specPoly, specPoly, prod_X_sub_C_nextCoeff, prod_X_sub_C_nextCoeff] at h1
  rw [hs]
  push_cast
  linear_combination h1

end Counting

end TheoryLayer.Proofs.DiscreteSeries.Pieri
