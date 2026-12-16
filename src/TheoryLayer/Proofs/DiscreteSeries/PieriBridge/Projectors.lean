import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Form

/-!
# The Pieri projectors as polynomials in the matrix of generators

Untrusted proof code. Pure linear algebra, Mathlib and the folder `Pieri` only.

Let `(M, β, E, v, a)` be a unitary highest weight module of `gl_p` for a positive definite Hermitian form `β`
(`IsUnitaryHWForm`), `𝔸 = (E_ij)`, `l_k = a_k − rank k`. By `Spectrum.lean` the matrix `𝔸ᵀ` is annihilated by
`c⁺ = Π_{k : IsPlus a k} (X − (l_k + 1))` and `𝔸` by `c⁻ = Π_{i : IsMinus a i} (X − (l_i + p))`, and the roots of
each polynomial are pairwise different. For a root, the Lagrange basis polynomial (`Lagrange.basis`) is `1` at this
root and `0` at the others. Evaluated at the matrix it gives the projector onto the eigenspace:

* `plusProj E a i`: the Lagrange basis polynomial of the root `l_i + 1` of `c⁺`, at `𝔸ᵀ`;
* `minusProj E a i`: the Lagrange basis polynomial of the root `l_i + p` of `c⁻`, at `𝔸`.

The general fact (`aeval_eq_zero_of_eval_nodes`): if `Π_k (x − v_k) = 0` in an algebra, with pairwise different
`v_k`, then `q(x) = 0` for every polynomial `q` vanishing at all `v_k`, because `Π_k (X − v_k)` divides `q`. Hence
(`sum_lagrange`, `lagrange_mul_self`, `lagrange_mul_of_ne`, `mul_lagrange`) the elements `e_i = L_i(x)` are
idempotents with `e_i e_j = 0` for `i ≠ j`, `Σ_i e_i = 1` and `x e_i = v_i e_i`.

For the projectors this gives: they are idempotent, pairwise orthogonal, sum to `1` over the allowed rows, and
`𝔸ᵀ plusProj_i = (l_i + 1) plusProj_i`, `𝔸 minusProj_i = (l_i + p) minusProj_i`. For a row `i` which is not allowed
the definition still makes sense and gives `0` (`plusProj_eq_zero`, `minusProj_eq_zero`).

On `n → M` (through `Pieri.act`): `plusProj_i` is the identity on the eigenspace of `act 𝔸ᵀ` of eigenvalue `l_i + 1`
and maps into it; it commutes with the gl-family `tensorV E` of `M ⊗ V`; and it is self-adjoint for the form
`Σ_i β(w_i, w'_i)` (`hermF β`), because `act 𝔸ᵀ` is self-adjoint and the Lagrange polynomial has real coefficients.
The same holds for `minusProj_i`, `act 𝔸` and the family `tensorVdual E` of `M ⊗ V*`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open Matrix Polynomial
open TheoryLayer.Proofs.DiscreteSeries
open TheoryLayer.Proofs.DiscreteSeries.Pieri

/-! ## Lagrange idempotents in an algebra -/

section Lagrange

variable {R : Type} [Ring R] [Algebra ℂ R] {ι : Type} [DecidableEq ι] (x : R) {s : Finset ι} {v : ι → ℂ}

omit [DecidableEq ι] in
/-- If `Π_{k ∈ s} (x − v_k) = 0` with pairwise different `v_k`, then `q(x) = 0` for every polynomial `q` vanishing at
all `v_k`. -/
theorem aeval_eq_zero_of_eval_nodes (hv : Set.InjOn v s) (hx : aeval x (∏ k ∈ s, (X - C (v k))) = 0) (q : ℂ[X])
    (hq : ∀ k ∈ s, q.eval (v k) = 0) : aeval x q = 0 := by
  have hdvd : (∏ k ∈ s, (X - C (v k))) ∣ q := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun k hk => dvd_iff_isRoot.2 (hq k hk)
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h => hij (hv hi hj h)).isUnit
  obtain ⟨r, rfl⟩ := hdvd
  rw [map_mul, hx, zero_mul]

/-- The Lagrange idempotents sum to `1`. -/
theorem sum_lagrange (hv : Set.InjOn v s) (hx : aeval x (∏ k ∈ s, (X - C (v k))) = 0) :
    ∑ i ∈ s, aeval x (Lagrange.basis s v i) = 1 := by
  have h := aeval_eq_zero_of_eval_nodes x hv hx (∑ i ∈ s, Lagrange.basis s v i - 1) fun k hk => by
    rw [eval_sub, eval_finsetSum, eval_one, Finset.sum_eq_single k, Lagrange.eval_basis_self hv hk, sub_self]
    · exact fun j _ hjk => Lagrange.eval_basis_of_ne hjk hk
    · exact fun hk' => absurd hk hk'
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

/-- The Lagrange idempotents are idempotent. -/
theorem lagrange_mul_self (hv : Set.InjOn v s) (hx : aeval x (∏ k ∈ s, (X - C (v k))) = 0) {i : ι} (hi : i ∈ s) :
    aeval x (Lagrange.basis s v i) * aeval x (Lagrange.basis s v i) = aeval x (Lagrange.basis s v i) := by
  have h := aeval_eq_zero_of_eval_nodes x hv hx
    (Lagrange.basis s v i * Lagrange.basis s v i - Lagrange.basis s v i) fun k hk => by
      rw [eval_sub, eval_mul]
      by_cases hik : i = k
      · subst hik
        rw [Lagrange.eval_basis_self hv hi, mul_one, sub_self]
      · rw [Lagrange.eval_basis_of_ne hik hk, mul_zero, sub_self]
  rw [map_sub, map_mul, sub_eq_zero] at h
  exact h

/-- Two different Lagrange idempotents have product `0`. -/
theorem lagrange_mul_of_ne (hv : Set.InjOn v s) (hx : aeval x (∏ k ∈ s, (X - C (v k))) = 0) {i j : ι}
    (hij : i ≠ j) : aeval x (Lagrange.basis s v i) * aeval x (Lagrange.basis s v j) = 0 := by
  have h := aeval_eq_zero_of_eval_nodes x hv hx (Lagrange.basis s v i * Lagrange.basis s v j) fun k hk => by
    rw [eval_mul]
    by_cases hik : i = k
    · subst hik
      rw [Lagrange.eval_basis_of_ne (Ne.symm hij) hk, mul_zero]
    · rw [Lagrange.eval_basis_of_ne hik hk, zero_mul]
  rw [map_mul] at h
  exact h

/-- `x e_i = v_i e_i` for the Lagrange idempotents. -/
theorem mul_lagrange (hv : Set.InjOn v s) (hx : aeval x (∏ k ∈ s, (X - C (v k))) = 0) (i : ι) :
    x * aeval x (Lagrange.basis s v i) = v i • aeval x (Lagrange.basis s v i) := by
  have h := aeval_eq_zero_of_eval_nodes x hv hx ((X - C (v i)) * Lagrange.basis s v i) fun k hk => by
    rw [eval_mul]
    by_cases hik : i = k
    · subst hik
      simp
    · rw [Lagrange.eval_basis_of_ne hik hk, mul_zero]
  rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at h
  exact h

/-- The Lagrange basis polynomials with real nodes have real coefficients. -/
theorem map_conj_lagrange (s : Finset ι) (v : ι → ℂ) (hv : ∀ k, starRingEnd ℂ (v k) = v k) (i : ι) :
    (Lagrange.basis s v i).map (starRingEnd ℂ) = Lagrange.basis s v i := by
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, hv]

/-- A polynomial in an element commutes with what the element commutes with. -/
theorem commute_aeval {x y : R} (h : Commute x y) (φ : ℂ[X]) : Commute (aeval x φ) y := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add_left hq
  | monomial m z =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact (h.pow_left m).smul_left z

end Lagrange

/-! ## Self-adjoint operators for the form `Σ_i β(w_i, w'_i)` -/

section Herm

variable {n : Type} [Fintype n] {M : Type} [AddCommGroup M] [Module ℂ M] {β : M → M → ℂ}

theorem hermF_add_left (hβ : IsPosDefForm β) (w₁ w₂ w' : n → M) :
    hermF β (w₁ + w₂) w' = hermF β w₁ w' + hermF β w₂ w' := by
  simp only [hermF, Pi.add_apply, hβ.add_left, Finset.sum_add_distrib]

theorem hermF_add_right (hβ : IsPosDefForm β) (w w₁ w₂ : n → M) :
    hermF β w (w₁ + w₂) = hermF β w w₁ + hermF β w w₂ := by
  simp only [hermF, Pi.add_apply, hβ.add_right, Finset.sum_add_distrib]

theorem hermF_smul_left (hβ : IsPosDefForm β) (c : ℂ) (w w' : n → M) :
    hermF β (c • w) w' = starRingEnd ℂ c * hermF β w w' := by
  simp only [hermF, Pi.smul_apply, hβ.smul_left, Finset.mul_sum]

theorem hermF_smul_right (hβ : IsPosDefForm β) (c : ℂ) (w w' : n → M) :
    hermF β w (c • w') = c * hermF β w w' := by
  simp only [hermF, Pi.smul_apply, hβ.smul_right, Finset.mul_sum]

/-- The adjoint of a polynomial in a self-adjoint operator is the polynomial with the conjugate coefficients. -/
theorem hermF_aeval (hβ : IsPosDefForm β) {T : Module.End ℂ (n → M)}
    (hT : ∀ w w', hermF β (T w) w' = hermF β w (T w')) (φ : ℂ[X]) (w w' : n → M) :
    hermF β (aeval T φ w) w' = hermF β w (aeval T (φ.map (starRingEnd ℂ)) w') := by
  have hpow : ∀ m : ℕ, ∀ w w', hermF β ((T ^ m) w) w' = hermF β w ((T ^ m) w') := by
    intro m
    induction m with
    | zero => intro w w'; simp
    | succ m ih =>
      intro w w'
      rw [pow_succ, Module.End.mul_apply, ih, hT, ← Module.End.mul_apply, ← pow_succ']
      rw [pow_succ]
  induction φ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hermF_add_left hβ, hp, hq, Polynomial.map_add, map_add, LinearMap.add_apply,
      hermF_add_right hβ]
  | monomial m z =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      LinearMap.smul_apply, LinearMap.smul_apply, hermF_smul_left hβ, hermF_smul_right hβ, hpow]

end Herm

/-! ## The projectors -/

section Projectors

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [AddCommGroup M] [Module ℂ M]

/-- **The projector of `M ⊗ V` for the row `i`**: the Lagrange basis polynomial of the root `l_i + 1` of
`c⁺ = Π_{k : IsPlus a k} (X − (l_k + 1))`, evaluated at `𝔸ᵀ`. -/
def plusProj (E : n → n → Module.End ℂ M) (a : n → ℤ) (i : n) : Matrix n n (Module.End ℂ M) :=
  aeval (of E)ᵀ (Lagrange.basis (Finset.univ.filter (IsPlus a)) (fun k => (ell a k : ℂ) + 1) i)

/-- **The projector of `M ⊗ V*` for the row `i`**: the Lagrange basis polynomial of the root `l_i + p` of
`c⁻ = Π_{k : IsMinus a k} (X − (l_k + p))`, evaluated at `𝔸`. -/
def minusProj (E : n → n → Module.End ℂ M) (a : n → ℤ) (i : n) : Matrix n n (Module.End ℂ M) :=
  aeval (of E) (Lagrange.basis (Finset.univ.filter (IsMinus a)) (fun k => (ell a k : ℂ) + Fintype.card n) i)

variable {β : M → M → ℂ} {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

/-- The action of a polynomial in a matrix over `End M` on `n → M`. -/
theorem act_aeval (X : Matrix n n (Module.End ℂ M)) (φ : ℂ[X]) : act (aeval X φ) = aeval (act X) φ :=
  (Polynomial.aeval_algHom_apply (act (n := n) (M := M)).toAlgHom X φ).symm

/-- The projectors of `M ⊗ V` commute with the gl-family of `M ⊗ V`. -/
theorem commute_plusProj_tensorV (hE : Crossing.IsGlFamily E) (a : n → ℤ) (i c d : n) :
    Commute (act (plusProj E a i)) (tensorV E c d) := by
  rw [plusProj, act_aeval]
  exact commute_aeval (act_transpose_comm_tensorV hE c d) _

/-- The projectors of `M ⊗ V*` commute with the gl-family of `M ⊗ V*`. -/
theorem commute_minusProj_tensorVdual (hE : Crossing.IsGlFamily E) (a : n → ℤ) (i c d : n) :
    Commute (act (minusProj E a i)) (tensorVdual E c d) := by
  rw [minusProj, act_aeval]
  exact commute_aeval (act_comm_tensorVdual hE c d) _

variable [FiniteDimensional ℂ M]

theorem injOn_plus (h : IsUnitaryHWForm β E v a) :
    Set.InjOn (fun k => (ell a k : ℂ) + 1) (Finset.univ.filter (IsPlus a) : Finset n) := by
  intro i _ j _ hij
  exact h.ell_injective (by simpa using hij)

theorem injOn_minus (h : IsUnitaryHWForm β E v a) :
    Set.InjOn (fun k => (ell a k : ℂ) + Fintype.card n) (Finset.univ.filter (IsMinus a) : Finset n) := by
  intro i _ j _ hij
  exact h.ell_injective (by simpa using hij)

/-- **The projectors of `M ⊗ V` sum to `1`** over the rows which may receive a box. -/
theorem plusProj_sum (h : IsUnitaryHWForm β E v a) : ∑ i ∈ Finset.univ.filter (IsPlus a), plusProj E a i = 1 :=
  sum_lagrange _ (injOn_plus h) h.aeval_transpose_cPlus

/-- **The projectors of `M ⊗ V` are idempotent.** -/
theorem plusProj_mul_self (h : IsUnitaryHWForm β E v a) {i : n} (hi : IsPlus a i) :
    plusProj E a i * plusProj E a i = plusProj E a i :=
  lagrange_mul_self _ (injOn_plus h) h.aeval_transpose_cPlus (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

/-- **The projectors of `M ⊗ V` for different rows have product `0`.** -/
theorem plusProj_mul_of_ne (h : IsUnitaryHWForm β E v a) {i j : n} (hij : i ≠ j) :
    plusProj E a i * plusProj E a j = 0 :=
  lagrange_mul_of_ne _ (injOn_plus h) h.aeval_transpose_cPlus hij

/-- `𝔸ᵀ plusProj_i = (l_i + 1) plusProj_i`. -/
theorem transpose_mul_plusProj (h : IsUnitaryHWForm β E v a) (i : n) :
    (of E)ᵀ * plusProj E a i = ((ell a i : ℂ) + 1) • plusProj E a i :=
  mul_lagrange _ (injOn_plus h) h.aeval_transpose_cPlus i

/-- For a row `i` which may not receive a box, the Lagrange polynomial vanishes at all roots of `c⁺`, and
`plusProj E a i = 0`. -/
theorem plusProj_eq_zero (h : IsUnitaryHWForm β E v a) {i : n} (hi : ¬ IsPlus a i) : plusProj E a i = 0 :=
  aeval_eq_zero_of_eval_nodes _ (injOn_plus h) h.aeval_transpose_cPlus _ fun k hk =>
    Lagrange.eval_basis_of_ne (v := fun k => (ell a k : ℂ) + 1) (i := i) (j := k)
      (fun hik => hi (by rw [hik]; exact (Finset.mem_filter.1 hk).2)) hk

/-- **The projector of `M ⊗ V` for the row `i` maps into the eigenspace of `act 𝔸ᵀ` of eigenvalue `l_i + 1`.** -/
theorem act_transpose_act_plusProj (h : IsUnitaryHWForm β E v a) (i : n) (w : n → M) :
    act (of E)ᵀ (act (plusProj E a i) w) = ((ell a i : ℂ) + 1) • act (plusProj E a i) w := by
  rw [← Module.End.mul_apply, ← map_mul, transpose_mul_plusProj h, map_smul, LinearMap.smul_apply]

/-- **The projector of `M ⊗ V` for the row `i` is the identity on the eigenspace of `act 𝔸ᵀ` of eigenvalue
`l_i + 1`.** -/
theorem act_plusProj_of_eigen (h : IsUnitaryHWForm β E v a) {i : n} (hi : IsPlus a i) (w : n → M)
    (hw : act (of E)ᵀ w = ((ell a i : ℂ) + 1) • w) : act (plusProj E a i) w = w := by
  by_cases hw0 : w = 0
  · rw [hw0, map_zero]
  · rw [plusProj, act_aeval,
      Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hw, hw0⟩,
      Lagrange.eval_basis_self (v := fun k => (ell a k : ℂ) + 1) (injOn_plus h)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩), one_smul]

omit [FiniteDimensional ℂ M] in
/-- **The projectors of `M ⊗ V` are self-adjoint** for the form `Σ_i β(w_i, w'_i)`. -/
theorem hermF_plusProj (h : IsUnitaryHWForm β E v a) (i : n) (w w' : n → M) :
    hermF β (act (plusProj E a i) w) w' = hermF β w (act (plusProj E a i) w') := by
  rw [plusProj, act_aeval, hermF_aeval h.form h.hermF_act_transpose, map_conj_lagrange]
  intro k
  simp

/-- **The projectors of `M ⊗ V*` sum to `1`** over the rows which may lose a box. -/
theorem minusProj_sum (h : IsUnitaryHWForm β E v a) :
    ∑ i ∈ Finset.univ.filter (IsMinus a), minusProj E a i = 1 :=
  sum_lagrange _ (injOn_minus h) h.aeval_cMinus

/-- **The projectors of `M ⊗ V*` are idempotent.** -/
theorem minusProj_mul_self (h : IsUnitaryHWForm β E v a) {i : n} (hi : IsMinus a i) :
    minusProj E a i * minusProj E a i = minusProj E a i :=
  lagrange_mul_self _ (injOn_minus h) h.aeval_cMinus (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

/-- **The projectors of `M ⊗ V*` for different rows have product `0`.** -/
theorem minusProj_mul_of_ne (h : IsUnitaryHWForm β E v a) {i j : n} (hij : i ≠ j) :
    minusProj E a i * minusProj E a j = 0 :=
  lagrange_mul_of_ne _ (injOn_minus h) h.aeval_cMinus hij

/-- `𝔸 minusProj_i = (l_i + p) minusProj_i`. -/
theorem mul_minusProj (h : IsUnitaryHWForm β E v a) (i : n) :
    of E * minusProj E a i = ((ell a i : ℂ) + Fintype.card n) • minusProj E a i :=
  mul_lagrange _ (injOn_minus h) h.aeval_cMinus i

/-- For a row `i` which may not lose a box, the Lagrange polynomial vanishes at all roots of `c⁻`, and
`minusProj E a i = 0`. -/
theorem minusProj_eq_zero (h : IsUnitaryHWForm β E v a) {i : n} (hi : ¬ IsMinus a i) : minusProj E a i = 0 :=
  aeval_eq_zero_of_eval_nodes _ (injOn_minus h) h.aeval_cMinus _ fun k hk =>
    Lagrange.eval_basis_of_ne (v := fun k => (ell a k : ℂ) + Fintype.card n) (i := i) (j := k)
      (fun hik => hi (by rw [hik]; exact (Finset.mem_filter.1 hk).2)) hk

/-- **The projector of `M ⊗ V*` for the row `i` maps into the eigenspace of `act 𝔸` of eigenvalue `l_i + p`.** -/
theorem act_act_minusProj (h : IsUnitaryHWForm β E v a) (i : n) (w : n → M) :
    act (of E) (act (minusProj E a i) w) = ((ell a i : ℂ) + Fintype.card n) • act (minusProj E a i) w := by
  rw [← Module.End.mul_apply, ← map_mul, mul_minusProj h, map_smul, LinearMap.smul_apply]

/-- **The projector of `M ⊗ V*` for the row `i` is the identity on the eigenspace of `act 𝔸` of eigenvalue
`l_i + p`.** -/
theorem act_minusProj_of_eigen (h : IsUnitaryHWForm β E v a) {i : n} (hi : IsMinus a i) (w : n → M)
    (hw : act (of E) w = ((ell a i : ℂ) + Fintype.card n) • w) : act (minusProj E a i) w = w := by
  by_cases hw0 : w = 0
  · rw [hw0, map_zero]
  · rw [minusProj, act_aeval,
      Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hw, hw0⟩,
      Lagrange.eval_basis_self (v := fun k => (ell a k : ℂ) + Fintype.card n) (injOn_minus h)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩), one_smul]

omit [FiniteDimensional ℂ M] in
/-- **The projectors of `M ⊗ V*` are self-adjoint** for the form `Σ_i β(w_i, w'_i)`. -/
theorem hermF_minusProj (h : IsUnitaryHWForm β E v a) (i : n) (w w' : n → M) :
    hermF β (act (minusProj E a i) w) w' = hermF β w (act (minusProj E a i) w') := by
  rw [minusProj, act_aeval, hermF_aeval h.form h.hermF_act, map_conj_lagrange]
  intro k
  simp

end Projectors

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
