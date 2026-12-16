import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Module

/-!
# The spectra of the Pieri operators

Untrusted proof code. Pure linear algebra.

Let `(M, E, v, a)` be a unitary highest weight module of `gl_p` (`IsUnitaryHW`), `𝔸 = (E_ij)` the matrix of the
generators, with entries in `End M`. Matrices over `End M` act on `n → M` (`act`, an algebra isomorphism
`Mat_n(End M) ≅ End(n → M)`): `(X w)_i = Σ_j X_ij w_j`. Identify `w : n → M` with `Σ_i w_i ⊗ e_i`. Then `n → M`
carries two gl-families (`tensorV_isGlFamily`, `tensorVdual_isGlFamily`):

* `tensorV E a b`, `w ↦ (E_ab w_i + δ_ia w_b)_i`: this is `M ⊗ V`, `V = ℂⁿ` the standard module;
* `tensorVdual E a b`, `w ↦ (E_ab w_i − δ_ib w_a)_i`: this is `M ⊗ V*`.

The operator `act 𝔸ᵀ` commutes with the first family and `act 𝔸` with the second (`act_transpose_comm_tensorV`,
`act_comm_tensorVdual`); they are self-adjoint for the Hermitian form `Σ_i ⟨w_i, w'_i⟩` (`herm`), and the adjoint
of `tensorV E a b` is `tensorV E b a`, the same for the dual family. The Casimir operators of the two families are
(`casimir_tensorV`, `casimir_tensorVdual`)

  `Σ_{a,b} (E_ab ⊗ 1 + 1 ⊗ e_ab)(E_ba ⊗ 1 + 1 ⊗ e_ba) = cas(a) + p + 2 act 𝔸ᵀ`,
  `Σ_{a,b} (E_ab ⊗ 1 − 1 ⊗ e_ba)(E_ba ⊗ 1 − 1 ⊗ e_ab) = cas(a) + p − 2 act 𝔸`.

Main results:

* `hw_tensorV` (T5): let `w ≠ 0` be killed by all `tensorV E i j`, `i < j`, and be an eigenvector of all
  `tensorV E j j`. Let `k` be the last row with `w_k ≠ 0`. The `k`-th component of `tensorV E i j w` is `E_ij w_k`
  for `i < j`, so `w_k` is a multiple of `v` (`IsUnitaryHW.hw_unique`). Comparing `k`-th components, the weight of `w`
  is `a + e_k`. By `weight_sub_nat`, `a_j − a_k − 1 ≥ 0` for `j < k` (`IsPlus a k`). By `casimir_apply_of_hw` the
  Casimir of the family multiplies `w` by `cas(a + e_k)`, hence
  `act 𝔸ᵀ w = ½ (cas(a + e_k) − cas(a) − p) w = (l_k + 1) w`, `l_k = a_k − rank k`.
* `hw_tensorVdual` (T5'): the same for the dual family, with `i` the first row with `w_i ≠ 0`, weight `a − e_i`,
  `IsMinus a i` and `act 𝔸 w = (l_i + p) w`.
* `spectrum_plus`, `spectrum_minus` (T6): every eigenvalue of `act 𝔸ᵀ` is `l_k + 1` with `IsPlus a k`, every
  eigenvalue of `act 𝔸` is `l_i + p` with `IsMinus a i`: an eigenspace is stable under the commuting gl-family, so
  it contains a highest weight vector (`exists_hw_vector`).
* `IsHerm.aeval_eq_zero`: an operator on `n → M` which is self-adjoint for `herm` is annihilated by every
  polynomial vanishing at its eigenvalues (the spectral theorem, transported from `PiLp 2`).
* `aeval_transpose_cPlus`, `aeval_cMinus` (T7): the characteristic identities
  `Π_{k : IsPlus a k} (𝔸ᵀ − (l_k + 1)) = 0` and `Π_{i : IsMinus a i} (𝔸 − (l_i + p)) = 0`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial
open scoped InnerProductSpace

section Algebra

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Matrices over `End M` act on `n → M`: `(X w)_i = Σ_j X_ij w_j`. This is an isomorphism of algebras
`Mat_n(End M) ≅ End(n → M)`. -/
def act : Matrix n n (Module.End ℂ M) ≃ₐ[ℂ] Module.End ℂ (n → M) :=
  (endVecAlgEquivMatrixEnd n ℂ ℂ M).symm

theorem act_apply (X : Matrix n n (Module.End ℂ M)) (w : n → M) (i : n) : act X w i = ∑ j, X i j (w j) :=
  rfl

/-- The gl-family of `M ⊗ V`: `(E_ab ⊗ 1 + 1 ⊗ e_ab) w = (E_ab w_i + δ_ia w_b)_i`. -/
def tensorV (E : n → n → Module.End ℂ M) (a b : n) : Module.End ℂ (n → M) where
  toFun w i := E a b (w i) + if i = a then w b else 0
  map_add' w w' := by
    ext i
    simp only [Pi.add_apply, map_add]
    split_ifs <;> abel
  map_smul' c w := by
    ext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]
    split_ifs <;> simp

/-- The gl-family of `M ⊗ V*`: `(E_ab ⊗ 1 − 1 ⊗ e_ba) w = (E_ab w_i − δ_ib w_a)_i`. -/
def tensorVdual (E : n → n → Module.End ℂ M) (a b : n) : Module.End ℂ (n → M) where
  toFun w i := E a b (w i) - if i = b then w a else 0
  map_add' w w' := by
    ext i
    simp only [Pi.add_apply, map_add]
    split_ifs <;> abel
  map_smul' c w := by
    ext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]
    split_ifs <;> simp

omit [Fintype n] in
theorem tensorV_apply (E : n → n → Module.End ℂ M) (a b : n) (w : n → M) (i : n) :
    tensorV E a b w i = E a b (w i) + if i = a then w b else 0 :=
  rfl

omit [Fintype n] in
theorem tensorVdual_apply (E : n → n → Module.End ℂ M) (a b : n) (w : n → M) (i : n) :
    tensorVdual E a b w i = E a b (w i) - if i = b then w a else 0 :=
  rfl

variable {E : n → n → Module.End ℂ M}

omit [Fintype n] in
/-- **T4.** `tensorV E` is a gl-family. -/
theorem tensorV_isGlFamily (hE : Crossing.IsGlFamily E) : Crossing.IsGlFamily (tensorV E) := by
  intro a b c d
  refine LinearMap.ext fun w => funext fun i => ?_
  have hgl := comm_apply hE a b c d (w i)
  have h1 : ((if b = c then tensorV E a d else 0) - (if d = a then tensorV E c b else 0)) w i =
      (if b = c then tensorV E a d w i else 0) - (if d = a then tensorV E c b w i else 0) := by
    split_ifs <;> simp
  rw [h1]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, tensorV_apply, map_add, hgl]
  split_ifs <;> (try simp only [map_zero]) <;> abel

omit [Fintype n] in
/-- **T4.** `tensorVdual E` is a gl-family. -/
theorem tensorVdual_isGlFamily (hE : Crossing.IsGlFamily E) : Crossing.IsGlFamily (tensorVdual E) := by
  intro a b c d
  refine LinearMap.ext fun w => funext fun i => ?_
  have hgl := comm_apply hE a b c d (w i)
  have h1 : ((if b = c then tensorVdual E a d else 0) - (if d = a then tensorVdual E c b else 0)) w i =
      (if b = c then tensorVdual E a d w i else 0) - (if d = a then tensorVdual E c b w i else 0) := by
    split_ifs <;> simp
  rw [h1]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, tensorVdual_apply, map_sub, hgl,
    eq_comm (a := a) (b := d), eq_comm (a := c) (b := b)]
  split_ifs <;> (try simp only [map_zero]) <;> abel

/-- **T4.** `act 𝔸ᵀ` commutes with the family `tensorV E`. -/
theorem act_transpose_comm_tensorV (hE : Crossing.IsGlFamily E) (a b : n) :
    Commute (act (of E)ᵀ) (tensorV E a b) := by
  refine LinearMap.ext fun w => funext fun i => ?_
  have h1 : ∀ j, E j i (E a b (w j)) = E a b (E j i (w j)) +
      ((if i = a then E j b (w j) else 0) - (if b = j then E a i (w j) else 0)) :=
    fun j => comm_apply hE j i a b (w j)
  have h2 : ∀ j, E j i (if j = a then w b else 0) = if j = a then E a i (w b) else 0 := by
    intro j
    split_ifs with h
    · rw [h]
    · simp
  simp only [Module.End.mul_apply, act_apply, transpose_apply, of_apply, tensorV_apply, map_add, map_sum, h1, h2,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> (try simp only [Finset.sum_const_zero]) <;> abel

/-- **T4.** `act 𝔸` commutes with the family `tensorVdual E`. -/
theorem act_comm_tensorVdual (hE : Crossing.IsGlFamily E) (a b : n) :
    Commute (act (of E)) (tensorVdual E a b) := by
  refine LinearMap.ext fun w => funext fun i => ?_
  have h1 : ∀ j, E i j (E a b (w j)) = E a b (E i j (w j)) +
      ((if j = a then E i b (w j) else 0) - (if b = i then E a j (w j) else 0)) :=
    fun j => comm_apply hE i j a b (w j)
  have h2 : ∀ j, E i j (if j = b then w a else 0) = if j = b then E i b (w a) else 0 := by
    intro j
    split_ifs with h
    · rw [h]
    · simp
  simp only [Module.End.mul_apply, act_apply, of_apply, tensorVdual_apply, map_sub, map_sum, h1, h2,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    eq_comm (a := b) (b := i)]
  split_ifs <;> (try simp only [Finset.sum_const_zero]) <;> abel

omit [Module ℂ M] in
theorem sum_sum_ite (f : n → M) (i : n) : ∑ x, ∑ y, (if i = x then f y else 0) = ∑ y, f y := by
  rw [Finset.sum_comm]
  simp

/-- The Casimir of the family `tensorV E`: `C ⊗ 1 + p + 2 act 𝔸ᵀ`, with `C = Σ_{a,b} E_ab E_ba`. -/
theorem casimir_tensorV_apply (E : n → n → Module.End ℂ M) (w : n → M) (i : n) :
    (∑ a, ∑ b, tensorV E a b (tensorV E b a w)) i =
      (∑ a, ∑ b, E a b (E b a (w i))) + (Fintype.card n : ℂ) • w i + (2 : ℂ) • act (of E)ᵀ w i := by
  have h1 : ∀ a b : n, E a b (if i = b then w a else 0) = if i = b then E a i (w a) else 0 := by
    intro a b
    split_ifs with h
    · rw [h]
    · simp
  have h2 : ∀ a b : n, (if i = a then E b a (w b) + w a else 0) =
      (if i = a then E b i (w b) + w i else 0) := by
    intro a b
    split_ifs with h
    · rw [h]
    · rfl
  simp only [Finset.sum_apply, tensorV_apply, map_add, h1, ite_true, h2, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, act_apply, transpose_apply, of_apply, sum_sum_ite, Finset.sum_const,
    Finset.card_univ, two_smul, Nat.cast_smul_eq_nsmul]
  abel

/-- The Casimir of the family `tensorVdual E`: `C ⊗ 1 + p − 2 act 𝔸`, with `C = Σ_{a,b} E_ab E_ba`. -/
theorem casimir_tensorVdual_apply (E : n → n → Module.End ℂ M) (w : n → M) (i : n) :
    (∑ a, ∑ b, tensorVdual E a b (tensorVdual E b a w)) i =
      (∑ a, ∑ b, E a b (E b a (w i))) + (Fintype.card n : ℂ) • w i - (2 : ℂ) • act (of E) w i := by
  have h1 : ∀ a b : n, E a b (if i = a then w b else 0) = if i = a then E i b (w b) else 0 := by
    intro a b
    split_ifs with h
    · rw [h]
    · simp
  have h2 : ∀ a b : n, (if i = b then E b a (w a) - w b else 0) =
      (if i = b then E i a (w a) - w i else 0) := by
    intro a b
    split_ifs with h
    · rw [h]
    · rfl
  simp only [Finset.sum_apply, tensorVdual_apply, map_sub, h1, ite_true, h2, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, act_apply, of_apply, sum_sum_ite, Finset.sum_const, Finset.card_univ,
    two_smul, Nat.cast_smul_eq_nsmul]
  abel

/-- `cas(μ + e_k) = cas(μ) + 2 μ_k + p + 2 − 2 rank k`. -/
theorem cas_add_single (μ : n → ℂ) (k : n) :
    cas (fun j => μ j + if j = k then 1 else 0) = cas μ + 2 * μ k + Fintype.card n + 2 - 2 * rank k := by
  have h1 : ∀ j, (μ j + if j = k then (1 : ℂ) else 0) ^ 2 = μ j ^ 2 + if j = k then 2 * μ j + 1 else 0 := by
    intro j
    split_ifs <;> ring
  have h2 : ∀ j, ((Fintype.card n : ℂ) + 1 - 2 * rank j) * (μ j + if j = k then 1 else 0) =
      ((Fintype.card n : ℂ) + 1 - 2 * rank j) * μ j + if j = k then (Fintype.card n : ℂ) + 1 - 2 * rank j else 0 := by
    intro j
    split_ifs <;> ring
  simp only [cas, h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- `cas(μ − e_i) = cas(μ) − 2 μ_i − p + 2 rank i`. -/
theorem cas_sub_single (μ : n → ℂ) (i : n) :
    cas (fun j => μ j - if j = i then 1 else 0) = cas μ - 2 * μ i - Fintype.card n + 2 * rank i := by
  have h1 : ∀ j, (μ j - if j = i then (1 : ℂ) else 0) ^ 2 = μ j ^ 2 + if j = i then -2 * μ j + 1 else 0 := by
    intro j
    split_ifs <;> ring
  have h2 : ∀ j, ((Fintype.card n : ℂ) + 1 - 2 * rank j) * (μ j - if j = i then 1 else 0) =
      ((Fintype.card n : ℂ) + 1 - 2 * rank j) * μ j +
        if j = i then -((Fintype.card n : ℂ) + 1 - 2 * rank j) else 0 := by
    intro j
    split_ifs <;> ring
  simp only [cas, h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end Algebra

section Hermitian

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- The Hermitian form on `n → M`: `Σ_i ⟨w_i, w'_i⟩`. -/
def herm (w w' : n → M) : ℂ := ∑ i, ⟪w i, w' i⟫_ℂ

/-- An operator on `n → M` is self-adjoint for the Hermitian form `herm`. -/
def IsHerm (T : Module.End ℂ (n → M)) : Prop := ∀ w w', herm (T w) w' = herm w (T w')

omit [LinearOrder n] in
/-- **The spectral theorem** in the form used here: an operator on `n → M` self-adjoint for `herm` is annihilated by
every polynomial which vanishes at all its eigenvalues. -/
theorem IsHerm.aeval_eq_zero [FiniteDimensional ℂ M] {T : Module.End ℂ (n → M)} (hT : IsHerm T) (q : ℂ[X])
    (hq : ∀ μ, T.HasEigenvalue μ → q.IsRoot μ) : aeval T q = 0 := by
  let e : (n → M) ≃ₗ[ℂ] PiLp 2 (fun _ : n => M) := (WithLp.linearEquiv 2 ℂ (n → M)).symm
  let T' : Module.End ℂ (PiLp 2 fun _ : n => M) := e.conjAlgEquiv ℂ T
  have hT' : ∀ x, T' x = e (T (e.symm x)) := fun x => rfl
  have hsym : T'.IsSymmetric := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact hT (e.symm x) (e.symm y)
  have htop : ⨆ μ, Module.End.eigenspace T' μ = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.1 hsym.orthogonalComplement_iSup_eigenspaces_eq_bot
  have h0 : aeval T' q = 0 := by
    refine LinearMap.ext fun x => ?_
    have hx : x ∈ ⨆ μ, Module.End.eigenspace T' μ := by
      rw [htop]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x => aeval T' q x = (0 : Module.End ℂ _) x) hx
      (fun μ x hx => ?_) (by simp) (fun x y hx hy => by simp [hx, hy])
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [Module.End.aeval_apply_of_hasEigenvector ⟨hx, hx0⟩]
      have hμ : T.HasEigenvalue μ := by
        refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm x) ⟨?_, by simpa using hx0⟩
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have h1 := congrArg e.symm hx
        rw [hT', LinearEquiv.symm_apply_apply, map_smul] at h1
        exact h1
      have h2 : q.eval μ = 0 := hq μ hμ
      simp [h2]
  have h1 := Polynomial.aeval_algHom_apply (e.conjAlgEquiv ℂ).toAlgHom T q
  have h2 : (e.conjAlgEquiv ℂ) (aeval T q) = 0 := h1.symm.trans h0
  exact (map_eq_zero_iff _ (e.conjAlgEquiv ℂ).injective).1 h2

variable {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

theorem herm_ite_left (w' : n → M) (k : n) (x : M) :
    ∑ i, ⟪if i = k then x else 0, w' i⟫_ℂ = ⟪x, w' k⟫_ℂ := by
  have h : ∀ i, ⟪if i = k then x else 0, w' i⟫_ℂ = if i = k then ⟪x, w' i⟫_ℂ else 0 := by
    intro i
    split_ifs <;> simp
  simp [h]

theorem herm_ite_right (w : n → M) (k : n) (x : M) :
    ∑ i, ⟪w i, if i = k then x else 0⟫_ℂ = ⟪w k, x⟫_ℂ := by
  have h : ∀ i, ⟪w i, if i = k then x else 0⟫_ℂ = if i = k then ⟪w i, x⟫_ℂ else 0 := by
    intro i
    split_ifs <;> simp
  simp [h]

/-- **T4.** The adjoint of `tensorV E i j` is `tensorV E j i`. -/
theorem herm_tensorV (h : IsUnitaryHW E v a) (i j : n) (w w' : n → M) :
    herm (tensorV E i j w) w' = herm w (tensorV E j i w') := by
  simp only [herm, tensorV_apply, inner_add_left, inner_add_right, Finset.sum_add_distrib, h.adj,
    herm_ite_left, herm_ite_right]

/-- **T4.** The adjoint of `tensorVdual E i j` is `tensorVdual E j i`. -/
theorem herm_tensorVdual (h : IsUnitaryHW E v a) (i j : n) (w w' : n → M) :
    herm (tensorVdual E i j w) w' = herm w (tensorVdual E j i w') := by
  simp only [herm, tensorVdual_apply, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib, h.adj,
    herm_ite_left, herm_ite_right]

/-- **T4.** `act 𝔸ᵀ` is self-adjoint. -/
theorem isHerm_act_transpose (h : IsUnitaryHW E v a) : IsHerm (act (of E)ᵀ) := by
  intro w w'
  simp only [herm, act_apply, transpose_apply, of_apply, sum_inner, inner_sum, h.adj]
  exact Finset.sum_comm

/-- **T4.** `act 𝔸` is self-adjoint. -/
theorem isHerm_act (h : IsUnitaryHW E v a) : IsHerm (act (of E)) := by
  intro w w'
  simp only [herm, act_apply, of_apply, sum_inner, inner_sum, h.adj]
  exact Finset.sum_comm

/-- **T4.** The Casimir of the family `tensorV E` is `cas(a) + p + 2 act 𝔸ᵀ`. -/
theorem casimir_tensorV (h : IsUnitaryHW E v a) :
    ∑ i, ∑ j, tensorV E i j * tensorV E j i =
      (cas (fun k => (a k : ℂ)) + Fintype.card n) • 1 + (2 : ℂ) • act (of E)ᵀ := by
  refine LinearMap.ext fun w => funext fun i => ?_
  have h1 := casimir_tensorV_apply E w i
  have h2 := congrArg (fun T : Module.End ℂ M => T (w i)) h.casimir_eq
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply] at h2
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.add_apply, Pi.smul_apply]
  rw [h1, h2, add_smul]

/-- **T4.** The Casimir of the family `tensorVdual E` is `cas(a) + p − 2 act 𝔸`. -/
theorem casimir_tensorVdual (h : IsUnitaryHW E v a) :
    ∑ i, ∑ j, tensorVdual E i j * tensorVdual E j i =
      (cas (fun k => (a k : ℂ)) + Fintype.card n) • 1 - (2 : ℂ) • act (of E) := by
  refine LinearMap.ext fun w => funext fun i => ?_
  have h1 := casimir_tensorVdual_apply E w i
  have h2 := congrArg (fun T : Module.End ℂ M => T (w i)) h.casimir_eq
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply] at h2
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, Pi.sub_apply, Pi.smul_apply]
  rw [h1, h2, add_smul]

end Hermitian

section Spectrum

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

/-- **T5.** A highest weight vector `w` of the family `tensorV E` (a joint eigenvector of the `tensorV E j j` killed by
the `tensorV E i j`, `i < j`): if `k` is its last non-zero component then `IsPlus a k`, `w_k` is a non-zero multiple of
`v`, the weight of `w` is `a + e_k`, and `act 𝔸ᵀ w = (l_k + 1) w`. -/
theorem hw_tensorV (h : IsUnitaryHW E v a) (w : n → M) (hw0 : w ≠ 0) (hr : ∀ i j, i < j → tensorV E i j w = 0)
    (hd : ∀ j, ∃ μ : ℂ, tensorV E j j w = μ • w) :
    ∃ k, IsPlus a k ∧ (∃ c : ℂ, c ≠ 0 ∧ w k = c • v) ∧ (∀ m, k < m → w m = 0) ∧
      (∀ j, tensorV E j j w = ((a j : ℂ) + if j = k then 1 else 0) • w) ∧
      act (of E)ᵀ w = ((ell a k : ℂ) + 1) • w := by
  classical
  -- the last row with a non-zero component
  obtain ⟨k, hk, hmax⟩ : ∃ k, w k ≠ 0 ∧ ∀ m, k < m → w m = 0 := by
    have hne : (Finset.univ.filter fun i => w i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      exact ⟨i, by simpa using hi⟩
    refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun m hm => ?_⟩
    by_contra hm0
    exact absurd (Finset.le_max' _ m (by simpa using hm0)) (not_le.2 hm)
  have hraise : ∀ i j, i < j → E i j (w k) = 0 := by
    intro i j hij
    have h1 := congrFun (hr i j hij) k
    rw [tensorV_apply] at h1
    by_cases hki : k = i
    · have h2 : w j = 0 := hmax j (hki ▸ hij)
      simpa [h2] using h1
    · simpa [hki] using h1
  obtain ⟨c, hc⟩ := h.hw_unique (w k) hraise
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hk (by simpa using hc)
  choose μ hμ using hd
  have hμk : ∀ j, μ j = (a j : ℂ) + if j = k then 1 else 0 := by
    intro j
    have h1 := congrFun (hμ j) k
    rw [tensorV_apply, Pi.smul_apply] at h1
    have h2 : E j j (w k) = (a j : ℂ) • w k := by
      rw [hc, map_smul, h.weight, smul_comm]
    have h3 : (if k = j then w j else 0) = (if j = k then (1 : ℂ) else 0) • w k := by
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [hjk, Ne.symm hjk]
    rw [h2, h3, ← add_smul] at h1
    exact (smul_left_injective ℂ hk h1).symm
  have hwt : ∀ j, tensorV E j j w = ((a j : ℂ) + if j = k then 1 else 0) • w := fun j => by
    rw [← hμk]
    exact hμ j
  have hplus : IsPlus a k := by
    intro j hjk
    obtain ⟨m, hm⟩ := weight_sub_nat (tensorV_isGlFamily h.gl) hjk.ne w hw0 _ _ (hwt j) (hwt k) (hr j k hjk)
    simp only [hjk.ne, ite_false, ite_true, add_zero] at hm
    have h1 : a j - (a k + 1) = (m : ℤ) := by exact_mod_cast hm
    have h2 := Int.natCast_nonneg m
    omega
  refine ⟨k, hplus, ⟨c, hc0, hc⟩, hmax, hwt, ?_⟩
  -- the Casimir of the family on `w`
  have hcas := casimir_apply_of_hw (tensorV_isGlFamily h.gl) w _ hwt hr
  have hcas2 := congrArg (fun T : Module.End ℂ (n → M) => T w) (casimir_tensorV h)
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply] at hcas2
  rw [hcas, cas_add_single] at hcas2
  apply smul_right_injective (n → M) (two_ne_zero' ℂ)
  show (2 : ℂ) • act (of E)ᵀ w = (2 : ℂ) • (((ell a k : ℂ) + 1) • w)
  have h3 : (2 : ℂ) • act (of E)ᵀ w =
      ((cas (fun k => (a k : ℂ)) + 2 * (a k : ℂ) + Fintype.card n + 2 - 2 * rank k) -
        (cas (fun k => (a k : ℂ)) + Fintype.card n)) • w := by
    rw [sub_smul, hcas2]
    abel
  rw [h3, smul_smul]
  congr 1
  simp only [ell]
  push_cast
  ring

/-- **T5'.** A highest weight vector `w` of the family `tensorVdual E`: if `i` is its first non-zero component then
`IsMinus a i`, `w_i` is a non-zero multiple of `v`, the weight of `w` is `a − e_i`, and `act 𝔸 w = (l_i + p) w`. -/
theorem hw_tensorVdual (h : IsUnitaryHW E v a) (w : n → M) (hw0 : w ≠ 0)
    (hr : ∀ i j, i < j → tensorVdual E i j w = 0) (hd : ∀ j, ∃ μ : ℂ, tensorVdual E j j w = μ • w) :
    ∃ i, IsMinus a i ∧ (∃ c : ℂ, c ≠ 0 ∧ w i = c • v) ∧ (∀ m, m < i → w m = 0) ∧
      (∀ j, tensorVdual E j j w = ((a j : ℂ) - if j = i then 1 else 0) • w) ∧
      act (of E) w = ((ell a i : ℂ) + Fintype.card n) • w := by
  classical
  -- the first row with a non-zero component
  obtain ⟨i, hi, hmin⟩ : ∃ i, w i ≠ 0 ∧ ∀ m, m < i → w m = 0 := by
    have hne : (Finset.univ.filter fun i => w i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      exact ⟨i, by simpa using hi⟩
    refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun m hm => ?_⟩
    by_contra hm0
    exact absurd (Finset.min'_le _ m (by simpa using hm0)) (not_le.2 hm)
  have hraise : ∀ b c, b < c → E b c (w i) = 0 := by
    intro b c hbc
    have h1 := congrFun (hr b c hbc) i
    rw [tensorVdual_apply] at h1
    by_cases hic : i = c
    · have h2 : w b = 0 := hmin b (hic ▸ hbc)
      simpa [h2] using h1
    · simpa [hic] using h1
  obtain ⟨c, hc⟩ := h.hw_unique (w i) hraise
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hi (by simpa using hc)
  choose μ hμ using hd
  have hμi : ∀ j, μ j = (a j : ℂ) - if j = i then 1 else 0 := by
    intro j
    have h1 := congrFun (hμ j) i
    rw [tensorVdual_apply, Pi.smul_apply] at h1
    have h2 : E j j (w i) = (a j : ℂ) • w i := by
      rw [hc, map_smul, h.weight, smul_comm]
    have h3 : (if i = j then w j else 0) = (if j = i then (1 : ℂ) else 0) • w i := by
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji, Ne.symm hji]
    rw [h2, h3, ← sub_smul] at h1
    exact (smul_left_injective ℂ hi h1).symm
  have hwt : ∀ j, tensorVdual E j j w = ((a j : ℂ) - if j = i then 1 else 0) • w := fun j => by
    rw [← hμi]
    exact hμ j
  have hminus : IsMinus a i := by
    intro j hij
    obtain ⟨m, hm⟩ :=
      weight_sub_nat (tensorVdual_isGlFamily h.gl) hij.ne w hw0 _ _ (hwt i) (hwt j) (hr i j hij)
    simp only [hij.ne', ite_false, ite_true, sub_zero] at hm
    have h1 : a i - 1 - a j = (m : ℤ) := by exact_mod_cast hm
    have h2 := Int.natCast_nonneg m
    omega
  refine ⟨i, hminus, ⟨c, hc0, hc⟩, hmin, hwt, ?_⟩
  -- the Casimir of the family on `w`
  have hcas := casimir_apply_of_hw (tensorVdual_isGlFamily h.gl) w _ hwt hr
  have hcas2 := congrArg (fun T : Module.End ℂ (n → M) => T w) (casimir_tensorVdual h)
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply] at hcas2
  rw [hcas, cas_sub_single] at hcas2
  apply smul_right_injective (n → M) (two_ne_zero' ℂ)
  show (2 : ℂ) • act (of E) w = (2 : ℂ) • (((ell a i : ℂ) + Fintype.card n) • w)
  have h3 : (2 : ℂ) • act (of E) w =
      ((cas (fun k => (a k : ℂ)) + Fintype.card n) -
        (cas (fun k => (a k : ℂ)) - 2 * (a i : ℂ) - Fintype.card n + 2 * rank i)) • w := by
    rw [sub_smul, hcas2]
    abel
  rw [h3, smul_smul]
  congr 1
  simp only [ell]
  push_cast
  ring

/-- **T6.** Every eigenvalue of `act 𝔸ᵀ` is `l_k + 1` for a row `k` with `IsPlus a k`. -/
theorem spectrum_plus (h : IsUnitaryHW E v a) (z : ℂ) (hz : (act (of E)ᵀ).HasEigenvalue z) :
    ∃ k, IsPlus a k ∧ z = (ell a k : ℂ) + 1 := by
  obtain ⟨w, hwU, hw0, ⟨μ, hμ⟩, hr⟩ := exists_hw_vector (tensorV_isGlFamily h.gl)
    (Module.End.eigenspace (act (of E)ᵀ) z) hz (fun i j x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have h1 := congrArg (fun T : Module.End ℂ (n → M) => T x) (act_transpose_comm_tensorV h.gl i j).eq
      simp only [Module.End.mul_apply] at h1
      rw [h1, hx, map_smul])
  obtain ⟨k, hk, -, -, -, hact⟩ := hw_tensorV h w hw0 hr (fun j => ⟨μ j, hμ j⟩)
  refine ⟨k, hk, ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hwU
  rw [hwU] at hact
  exact smul_left_injective ℂ hw0 hact

/-- **T6.** Every eigenvalue of `act 𝔸` is `l_i + p` for a row `i` with `IsMinus a i`. -/
theorem spectrum_minus (h : IsUnitaryHW E v a) (z : ℂ) (hz : (act (of E)).HasEigenvalue z) :
    ∃ i, IsMinus a i ∧ z = (ell a i : ℂ) + Fintype.card n := by
  obtain ⟨w, hwU, hw0, ⟨μ, hμ⟩, hr⟩ := exists_hw_vector (tensorVdual_isGlFamily h.gl)
    (Module.End.eigenspace (act (of E)) z) hz (fun i j x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have h1 := congrArg (fun T : Module.End ℂ (n → M) => T x) (act_comm_tensorVdual h.gl i j).eq
      simp only [Module.End.mul_apply] at h1
      rw [h1, hx, map_smul])
  obtain ⟨i, hi, -, -, -, hact⟩ := hw_tensorVdual h w hw0 hr (fun j => ⟨μ j, hμ j⟩)
  refine ⟨i, hi, ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hwU
  rw [hwU] at hact
  exact smul_left_injective ℂ hw0 hact

/-- The reduced characteristic polynomial of `𝔸ᵀ`: `Π_{k : IsPlus a k} (X − (l_k + 1))`. -/
def cPlus (a : n → ℤ) : ℂ[X] := ∏ k ∈ Finset.univ.filter (IsPlus a), (X - C ((ell a k : ℂ) + 1))

/-- The reduced characteristic polynomial of `𝔸`: `Π_{i : IsMinus a i} (X − (l_i + p))`. -/
def cMinus (a : n → ℤ) : ℂ[X] :=
  ∏ i ∈ Finset.univ.filter (IsMinus a), (X - C ((ell a i : ℂ) + Fintype.card n))

omit [FiniteDimensional ℂ M] in
/-- A polynomial identity for `act X` is one for `X`. -/
theorem aeval_eq_zero_of_act {X : Matrix n n (Module.End ℂ M)} {q : ℂ[X]} (hq : aeval (act X) q = 0) :
    aeval X q = 0 := by
  have h1 := Polynomial.aeval_algHom_apply (act (n := n) (M := M)).toAlgHom X q
  exact (map_eq_zero_iff _ (act (n := n) (M := M)).injective).1 (h1.symm.trans hq)

/-- **T7.** The characteristic identity `Π_{k : IsPlus a k} (𝔸ᵀ − (l_k + 1)) = 0`. -/
theorem aeval_transpose_cPlus (h : IsUnitaryHW E v a) : aeval (of E)ᵀ (cPlus a) = 0 := by
  refine aeval_eq_zero_of_act ((isHerm_act_transpose h).aeval_eq_zero _ fun z hz => ?_)
  obtain ⟨k, hk, rfl⟩ := spectrum_plus h z hz
  rw [IsRoot, cPlus, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) (by simp)

/-- **T7.** The characteristic identity `Π_{i : IsMinus a i} (𝔸 − (l_i + p)) = 0`. -/
theorem aeval_cMinus (h : IsUnitaryHW E v a) : aeval (of E) (cMinus a) = 0 := by
  refine aeval_eq_zero_of_act ((isHerm_act h).aeval_eq_zero _ fun z hz => ?_)
  obtain ⟨i, hi, rfl⟩ := spectrum_minus h z hz
  rw [IsRoot, cMinus, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) (by simp)

end Spectrum

end TheoryLayer.Proofs.DiscreteSeries.Pieri
