import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Reduced

/-!
# Unitary highest weight modules for a positive definite Hermitian form

Untrusted proof code. Pure linear algebra, Mathlib and the files of this folder only.

`IsUnitaryHW` is stated for a complex inner product space `M`. In applications the space is given first, with its
own vector space structure (for instance `J → ℂ`), and an invariant positive definite Hermitian form is found
afterwards. This file states the notion for a form given as a function:

* `IsPosDefForm β`: `β : M → M → ℂ` is additive and conjugate linear in the first variable, Hermitian
  (`conj β(y, x) = β(x, y)`) and positive definite.
* `IsUnitaryHWForm β E v a`: the same data as `IsUnitaryHW E v a`, with `β(E_ij x, y) = β(x, E_ji y)` in place of
  the condition on the inner product.

A form `β` with `IsPosDefForm β` makes `M` an inner product space with the same addition and scalar multiplication
(`InnerProductSpace.ofCore`), and `IsUnitaryHWForm β E v a` becomes `IsUnitaryHW E v a` for it (`toHW`). The
conclusions of the files of this folder are identities between matrices over `End M`, statements about the operators
`act`, `tensorV`, `tensorVdual` on `n → M`, or statements about the Hermitian form `Σ_i β(w_i, w'_i)` on `n → M`
(`hermF`). They do not mention the norm, so they hold for `IsUnitaryHWForm`: the theorems of the namespace
`IsUnitaryHWForm` below are those of `Module.lean`, `Spectrum.lean`, `Existence.lean` and `Reduced.lean`, with the same
names.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [AddCommGroup M] [Module ℂ M]

/-- **A positive definite Hermitian form** on a complex vector space: a function `β` of two vectors which is
additive and conjugate linear in the first variable, with `conj β(y, x) = β(x, y)`, `β(x, x) ≥ 0`, and `β(x, x) = 0`
only for `x = 0`. -/
structure IsPosDefForm (β : M → M → ℂ) : Prop where
  conj_symm : ∀ x y, starRingEnd ℂ (β y x) = β x y
  add_left : ∀ x y z, β (x + y) z = β x z + β y z
  smul_left : ∀ x y (r : ℂ), β (r • x) y = starRingEnd ℂ r * β x y
  re_nonneg : ∀ x, 0 ≤ (β x x).re
  definite : ∀ x, β x x = 0 → x = 0

namespace IsPosDefForm

variable {β : M → M → ℂ}

/-- The form as the core of an inner product space structure on `M`. -/
@[reducible] def core (hβ : IsPosDefForm β) : InnerProductSpace.Core ℂ M where
  inner := β
  conj_inner_symm := hβ.conj_symm
  re_inner_nonneg := hβ.re_nonneg
  add_left := hβ.add_left
  smul_left := hβ.smul_left
  definite := hβ.definite

theorem add_right (hβ : IsPosDefForm β) (x y z : M) : β x (y + z) = β x y + β x z := by
  rw [← hβ.conj_symm, hβ.add_left, map_add, hβ.conj_symm, hβ.conj_symm]

theorem smul_right (hβ : IsPosDefForm β) (x y : M) (r : ℂ) : β x (r • y) = r * β x y := by
  rw [← hβ.conj_symm, hβ.smul_left, map_mul, hβ.conj_symm, Complex.conj_conj]

theorem zero_left (hβ : IsPosDefForm β) (y : M) : β 0 y = 0 := by
  have h := hβ.smul_left 0 y 0
  simpa using h

theorem zero_right (hβ : IsPosDefForm β) (x : M) : β x 0 = 0 := by
  have h := hβ.smul_right x 0 0
  simpa using h

theorem sum_left (hβ : IsPosDefForm β) {ι : Type} (s : Finset ι) (f : ι → M) (y : M) :
    β (∑ i ∈ s, f i) y = ∑ i ∈ s, β (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hβ.zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hβ.add_left, ih]

theorem sum_right (hβ : IsPosDefForm β) {ι : Type} (s : Finset ι) (x : M) (f : ι → M) :
    β x (∑ i ∈ s, f i) = ∑ i ∈ s, β x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hβ.zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hβ.add_right, ih]

end IsPosDefForm

/-- **A finite-dimensional unitary highest weight module of `gl_p`, for a positive definite Hermitian form `β`**:
a gl-family `E` with `β(E_ij x, y) = β(x, E_ji y)` and a non-zero cyclic highest weight vector `v` of integral
weight `a`. -/
structure IsUnitaryHWForm (β : M → M → ℂ) (E : n → n → Module.End ℂ M) (v : M) (a : n → ℤ) : Prop where
  /-- `β` is a positive definite Hermitian form. -/
  form : IsPosDefForm β
  /-- `[E_ab, E_cd] = δ_bc E_ad − δ_da E_cb`. -/
  gl : Crossing.IsGlFamily E
  /-- `E_ij* = E_ji`. -/
  adj : ∀ (i j : n) (x y : M), β (E i j x) y = β x (E j i y)
  ne_zero : v ≠ 0
  /-- `v` has weight `a`. -/
  weight : ∀ k, E k k v = (a k : ℂ) • v
  /-- `v` is killed by the raising operators. -/
  raise : ∀ i j, i < j → E i j v = 0
  /-- `v` generates `M`. -/
  cyclic : ∀ W : Submodule ℂ M, v ∈ W → (∀ i j, ∀ x ∈ W, E i j x ∈ W) → W = ⊤

/-- The Hermitian form on `n → M` of a form `β` on `M`: `Σ_i β(w_i, w'_i)`. -/
def hermF (β : M → M → ℂ) (w w' : n → M) : ℂ := ∑ i, β (w i) (w' i)

namespace IsUnitaryHWForm

variable {β : M → M → ℂ} {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

set_option linter.style.haveILetI false

omit [Fintype n] in
/-- With the inner product of `β`, the module is a unitary highest weight module in the sense of `IsUnitaryHW`. -/
theorem toHW (h : IsUnitaryHWForm β E v a) :
    letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
    letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
    IsUnitaryHW E v a := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact ⟨h.gl, h.adj, h.ne_zero, h.weight, h.raise, h.cyclic⟩

variable [FiniteDimensional ℂ M]

omit [Fintype n] in
/-- **T1.** The highest weight is dominant: `a_j ≤ a_i` for `i ≤ j`. -/
theorem antitone (h : IsUnitaryHWForm β E v a) {i j : n} (hij : i ≤ j) : a j ≤ a i := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact h.toHW.antitone hij

/-- The shifted weights `l_k = a_k − rank k` are pairwise different. -/
theorem ell_injective (h : IsUnitaryHWForm β E v a) : Function.Injective (ell a) :=
  Pieri.ell_injective fun _ _ hij => h.antitone hij

omit [Fintype n] [FiniteDimensional ℂ M] in
/-- **T2.** A vector killed by all raising operators is a multiple of the highest weight vector. -/
theorem hw_unique (h : IsUnitaryHWForm β E v a) (u : M) (hu : ∀ i j, i < j → E i j u = 0) :
    ∃ c : ℂ, u = c • v := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact h.toHW.hw_unique u hu

omit [Fintype n] [FiniteDimensional ℂ M] in
/-- **T3 (Schur's lemma).** An endomorphism commuting with all `E_ij` is a scalar. -/
theorem central_scalar (h : IsUnitaryHWForm β E v a) (T : Module.End ℂ M) (hT : ∀ i j, Commute T (E i j)) :
    ∃ c : ℂ, T = c • 1 := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact h.toHW.central_scalar T hT

omit [FiniteDimensional ℂ M] in
/-- The trace of a polynomial in `𝔸` is a scalar. -/
theorem trace_aeval_scalar (h : IsUnitaryHWForm β E v a) (φ : ℂ[X]) :
    ∃ c : ℂ, trace (aeval (of E) φ) = c • 1 := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact h.toHW.trace_aeval_scalar φ

omit [FiniteDimensional ℂ M] in
/-- The trace of a polynomial in `𝔸ᵀ` is a scalar. -/
theorem trace_aeval_transpose_scalar (h : IsUnitaryHWForm β E v a) (φ : ℂ[X]) :
    ∃ c : ℂ, trace (aeval (of E)ᵀ φ) = c • 1 := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact h.toHW.trace_aeval_transpose_scalar φ

omit [FiniteDimensional ℂ M] in
/-- **The Casimir** `Σ_{a,b} E_ab E_ba` is the scalar `cas(a)`. -/
theorem casimir_eq (h : IsUnitaryHWForm β E v a) :
    ∑ i, ∑ j, E i j * E j i = cas (fun k => (a k : ℂ)) • 1 := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact h.toHW.casimir_eq

/-- **T5.** A highest weight vector `w` of the family `tensorV E`: if `k` is its last non-zero component then
`IsPlus a k`, `w_k` is a non-zero multiple of `v`, the weight of `w` is `a + e_k`, and `act 𝔸ᵀ w = (l_k + 1) w`. -/
theorem hw_tensorV (h : IsUnitaryHWForm β E v a) (w : n → M) (hw0 : w ≠ 0)
    (hr : ∀ i j, i < j → tensorV E i j w = 0) (hd : ∀ j, ∃ μ : ℂ, tensorV E j j w = μ • w) :
    ∃ k, IsPlus a k ∧ (∃ c : ℂ, c ≠ 0 ∧ w k = c • v) ∧ (∀ m, k < m → w m = 0) ∧
      (∀ j, tensorV E j j w = ((a j : ℂ) + if j = k then 1 else 0) • w) ∧
      act (of E)ᵀ w = ((ell a k : ℂ) + 1) • w := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.hw_tensorV h.toHW w hw0 hr hd

/-- **T5'.** A highest weight vector `w` of the family `tensorVdual E`: if `i` is its first non-zero component then
`IsMinus a i`, `w_i` is a non-zero multiple of `v`, the weight of `w` is `a − e_i`, and `act 𝔸 w = (l_i + p) w`. -/
theorem hw_tensorVdual (h : IsUnitaryHWForm β E v a) (w : n → M) (hw0 : w ≠ 0)
    (hr : ∀ i j, i < j → tensorVdual E i j w = 0) (hd : ∀ j, ∃ μ : ℂ, tensorVdual E j j w = μ • w) :
    ∃ i, IsMinus a i ∧ (∃ c : ℂ, c ≠ 0 ∧ w i = c • v) ∧ (∀ m, m < i → w m = 0) ∧
      (∀ j, tensorVdual E j j w = ((a j : ℂ) - if j = i then 1 else 0) • w) ∧
      act (of E) w = ((ell a i : ℂ) + Fintype.card n) • w := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.hw_tensorVdual h.toHW w hw0 hr hd

/-- **T6.** Every eigenvalue of `act 𝔸ᵀ` is `l_k + 1` for a row `k` with `IsPlus a k`. -/
theorem spectrum_plus (h : IsUnitaryHWForm β E v a) (z : ℂ) (hz : (act (of E)ᵀ).HasEigenvalue z) :
    ∃ k, IsPlus a k ∧ z = (ell a k : ℂ) + 1 := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.spectrum_plus h.toHW z hz

/-- **T6.** Every eigenvalue of `act 𝔸` is `l_i + p` for a row `i` with `IsMinus a i`. -/
theorem spectrum_minus (h : IsUnitaryHWForm β E v a) (z : ℂ) (hz : (act (of E)).HasEigenvalue z) :
    ∃ i, IsMinus a i ∧ z = (ell a i : ℂ) + Fintype.card n := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.spectrum_minus h.toHW z hz

/-- **T7.** The characteristic identity `Π_{k : IsPlus a k} (𝔸ᵀ − (l_k + 1)) = 0`. -/
theorem aeval_transpose_cPlus (h : IsUnitaryHWForm β E v a) : aeval (of E)ᵀ (cPlus a) = 0 := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.aeval_transpose_cPlus h.toHW

/-- **T7.** The characteristic identity `Π_{i : IsMinus a i} (𝔸 − (l_i + p)) = 0`. -/
theorem aeval_cMinus (h : IsUnitaryHWForm β E v a) : aeval (of E) (cMinus a) = 0 := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.aeval_cMinus h.toHW

/-- **T8.** For every row `k` with `IsPlus a k`, `l_k + 1` is an eigenvalue of `act 𝔸ᵀ`. -/
theorem hasEigenvalue_plus (h : IsUnitaryHWForm β E v a) (k : n) (hk : IsPlus a k) :
    (act (of E)ᵀ).HasEigenvalue ((ell a k : ℂ) + 1) := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.hasEigenvalue_plus h.toHW k hk

/-- **T8.** For every row `i` with `IsMinus a i`, `l_i + p` is an eigenvalue of `act 𝔸`. -/
theorem hasEigenvalue_minus (h : IsUnitaryHWForm β E v a) (i : n) (hi : IsMinus a i) :
    (act (of E)).HasEigenvalue ((ell a i : ℂ) + Fintype.card n) := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.hasEigenvalue_minus h.toHW i hi

/-- **T9, the reduced crossing identity**: `q⁻_z(𝔸)ᵀ = q⁺_{z−p}(𝔸ᵀ)` for the divided differences `q⁻_z` of `c⁻` at
`z` and `q⁺_{z−p}` of `c⁺` at `z − p`. -/
theorem reduced_crossing (h : IsUnitaryHWForm β E v a) (z : ℂ) :
    (aeval (of E) (Crossing.divDiff (cMinus a) z))ᵀ =
      aeval (of E)ᵀ (Crossing.divDiff (cPlus a) (z - Fintype.card n)) := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.reduced_crossing h.toHW z

/-- The scalar form of the reduced crossing identity: with `G = q⁻_z(𝔸)`,
`(z − p) Gᵀ − 𝔸ᵀ Gᵀ = c⁺(z − p)`. -/
theorem reduced_crossing_scalar (h : IsUnitaryHWForm β E v a) (z : ℂ) :
    (z - Fintype.card n) • (aeval (of E) (Crossing.divDiff (cMinus a) z))ᵀ -
        (of E)ᵀ * (aeval (of E) (Crossing.divDiff (cMinus a) z))ᵀ =
      (cPlus a).eval (z - Fintype.card n) • (1 : Matrix n n (Module.End ℂ M)) := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.reduced_crossing_scalar h.toHW z

omit [FiniteDimensional ℂ M] in
/-- **T4.** The adjoint of `tensorV E i j` for the form `hermF β` is `tensorV E j i`. -/
theorem hermF_tensorV (h : IsUnitaryHWForm β E v a) (i j : n) (w w' : n → M) :
    hermF β (tensorV E i j w) w' = hermF β w (tensorV E j i w') := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.herm_tensorV h.toHW i j w w'

omit [FiniteDimensional ℂ M] in
/-- **T4.** The adjoint of `tensorVdual E i j` for the form `hermF β` is `tensorVdual E j i`. -/
theorem hermF_tensorVdual (h : IsUnitaryHWForm β E v a) (i j : n) (w w' : n → M) :
    hermF β (tensorVdual E i j w) w' = hermF β w (tensorVdual E j i w') := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.herm_tensorVdual h.toHW i j w w'

omit [FiniteDimensional ℂ M] in
/-- **T4.** `act 𝔸ᵀ` is self-adjoint for the form `hermF β`. -/
theorem hermF_act_transpose (h : IsUnitaryHWForm β E v a) (w w' : n → M) :
    hermF β (act (of E)ᵀ w) w' = hermF β w (act (of E)ᵀ w') := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.isHerm_act_transpose h.toHW w w'

omit [FiniteDimensional ℂ M] in
/-- **T4.** `act 𝔸` is self-adjoint for the form `hermF β`. -/
theorem hermF_act (h : IsUnitaryHWForm β E v a) (w w' : n → M) :
    hermF β (act (of E) w) w' = hermF β w (act (of E) w') := by
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ h.form.core
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore h.form.core.toCore
  exact Pieri.isHerm_act h.toHW w w'

end IsUnitaryHWForm

omit [Fintype n] in
/-- A unitary highest weight module in the sense of `IsUnitaryHW` is one for the form given by its inner product. -/
theorem IsUnitaryHW.toForm {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {E : n → n → Module.End ℂ M}
    {v : M} {a : n → ℤ} (h : IsUnitaryHW E v a) : IsUnitaryHWForm (fun x y : M => inner ℂ x y) E v a where
  form :=
    { conj_symm := fun x y => inner_conj_symm x y
      add_left := fun x y z => inner_add_left x y z
      smul_left := fun x y r => inner_smul_left x y r
      re_nonneg := fun x => inner_self_nonneg (𝕜 := ℂ) (x := x)
      definite := fun _ hx => inner_self_eq_zero.1 hx }
  gl := h.gl
  adj := h.adj
  ne_zero := h.ne_zero
  weight := h.weight
  raise := h.raise
  cyclic := h.cyclic

end TheoryLayer.Proofs.DiscreteSeries.Pieri
