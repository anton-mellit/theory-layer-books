import Mathlib
import TheoryLayer.Proofs.HighestWeight.Generated

/-!
# Weights in finite-dimensional representations (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.HighestWeight.Classification`.

* `sl2_nat`: **a highest weight vector of an `sl₂`-triple has a natural number as eigenvalue.** If `[X, Y] = H`,
  `[H, Y] = −2Y`, `H v = c v`, `X v = 0`, `v ≠ 0`, then `c ∈ ℕ`: the vectors `Yᵏ v` satisfy `H Yᵏ v = (c − 2k) Yᵏ v`
  and `X Yᵏ⁺¹ v = (k + 1)(c − k) Yᵏ v`, so if `c ∉ ℕ` none of them vanishes and `H` would have infinitely many
  eigenvalues.
* `exists_common_eigenvector`: a commuting family of endomorphisms preserving a non-zero subspace has a common
  eigenvector in it.
* `eigenvalue_of_mem_gen`, `eq_smul_of_mem_gen'`: the eigenvalues of `R(diag f)` on `gen f R x` are `h₀ + s` with
  `s ∈ ℕ`, `h₀` the eigenvalue of `x`, and its eigenvectors of eigenvalue `h₀` are the multiples of `x`.
-/

namespace TheoryLayer.Proofs.HighestWeight

open Matrix

section Sl2

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem sl2_nat (X Y H : Module.End ℂ V) (hXY : X * Y - Y * X = H) (hHY : H * Y - Y * H = -(2 : ℂ) • Y)
    (v : V) (hv : v ≠ 0) (c : ℂ) (hH : H v = c • v) (hX : X v = 0) : ∃ m : ℕ, c = m := by
  by_contra hc
  push Not at hc
  let u : ℕ → V := fun k => (Y ^ k) v
  have hu : ∀ k, u (k + 1) = Y (u k) := fun k => by simp [u, pow_succ', Module.End.mul_apply]
  have hHu : ∀ k : ℕ, H (u k) = (c - 2 * k) • u k := by
    intro k
    induction k with
    | zero => simpa [u] using hH
    | succ k ih =>
      have h1 := congrArg (fun T : Module.End ℂ V => T (u k)) hHY
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, ih, map_smul] at h1
      rw [hu, sub_eq_iff_eq_add.mp h1]
      push_cast
      module
  have hXu : ∀ k : ℕ, X (u (k + 1)) = (((k : ℂ) + 1) * (c - k)) • u k := by
    intro k
    induction k with
    | zero =>
      have h1 := congrArg (fun T : Module.End ℂ V => T v) hXY
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hX, map_zero, sub_zero, hH] at h1
      simpa [u] using h1
    | succ k ih =>
      have h1 := congrArg (fun T : Module.End ℂ V => T (u (k + 1))) hXY
      simp only [LinearMap.sub_apply, Module.End.mul_apply, ih, map_smul, hHu] at h1
      rw [hu (k + 1), sub_eq_iff_eq_add.mp h1, ← hu]
      push_cast
      module
  have hne : ∀ k, u k ≠ 0 := by
    intro k
    induction k with
    | zero => simpa [u] using hv
    | succ k ih =>
      intro h0
      have h1 := hXu k
      rw [h0, map_zero] at h1
      rcases smul_eq_zero.1 h1.symm with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · have : ((k + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h3
          exact Nat.succ_ne_zero k (by exact_mod_cast this)
        · exact hc k (sub_eq_zero.1 h3)
      · exact ih h2
  have hinf : Set.Infinite {μ | H.HasEigenvalue μ} := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => c - 2 * k) ?_ ?_
    · intro a b hab
      have : (a : ℂ) = b := by
        have := hab
        simp only at this
        linear_combination (-(1 : ℂ) / 2) * this
      exact_mod_cast this
    · intro k
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (hHu k), hne k⟩
  exact hinf (Module.End.finite_hasEigenvalue H)

end Sl2

section Common

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type}

/-- **A commuting family of endomorphisms preserving a non-zero subspace has a common eigenvector in it.** -/
theorem exists_common_eigenvector (T : ι → Module.End ℂ V) (hT : ∀ a b, T a * T b = T b * T a) (s : Finset ι) :
    ∀ S : Submodule ℂ V, S ≠ ⊥ → (∀ a, ∀ v ∈ S, T a v ∈ S) →
      ∃ v ∈ S, v ≠ 0 ∧ ∀ a ∈ s, ∃ μ : ℂ, T a v = μ • v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S hS _
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    exact ⟨v, hv, hv0, by simp⟩
  | insert a s ha ih =>
    intro S hS hST
    have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T a).restrict (hST a))
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    let S' := S ⊓ (T a).eigenspace μ
    have hw' : (w : V) ∈ S' := by
      refine ⟨w.2, ?_⟩
      have := congrArg Subtype.val hw.apply_eq_smul
      show (w : V) ∈ (T a).eigenspace μ
      rw [Module.End.mem_eigenspace_iff]
      simpa using this
    have hS' : S' ≠ ⊥ := fun h => hw.2 (by
      have : (w : V) = 0 := by rw [h] at hw'; exact hw'
      exact Subtype.ext this)
    obtain ⟨v, ⟨hvS, hva⟩, hv0, hvs⟩ := ih S' hS' (fun b v ⟨hvS, hva⟩ => ⟨hST b v hvS, by
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hva ⊢
      rw [← Module.End.mul_apply, hT, Module.End.mul_apply, hva, map_smul]⟩)
    refine ⟨v, hvS, hv0, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨μ, Module.End.mem_eigenspace_iff.1 hva⟩
    · exact hvs b hb

end Common

section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {R : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ V}
  (hR : IsLieHom R) {x : V} {w : ι → ℂ} (hx : ∀ k, R (E k k) x = w k • x)
include hR hx

theorem gen_le_iSup : gen f R x ≤
    ⨆ s : ℕ, (R (diagonal (fun k => (f k : ℂ)))).eigenspace ((∑ k, (f k : ℂ) * w k) + s) := by
  rw [gen, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have h := word_eigen (f := f) hR hx l
  have hs := shift_nonneg l hl
  refine Submodule.mem_iSup_of_mem (shift f l).toNat ?_
  have : ((shift f l).toNat : ℂ) = (shift f l : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hs
  rw [this]
  exact h

/-- **The eigenvalues of `R(diag f)` on `gen f R x`** are `h₀ + s`, `s ∈ ℕ`. -/
theorem eigenvalue_of_mem_gen (y : V) (hy : y ∈ gen f R x) (hy0 : y ≠ 0) (μ : ℂ)
    (hμ : R (diagonal (fun k => (f k : ℂ))) y = μ • y) : ∃ s : ℕ, μ = (∑ k, (f k : ℂ) * w k) + s := by
  by_contra h
  push Not at h
  set H := R (diagonal (fun k => (f k : ℂ)))
  have hle : gen f R x ≤ ⨆ ν, ⨆ (_ : ν ≠ μ), H.eigenspace ν := by
    refine (gen_le_iSup hR hx).trans (iSup_le fun s => ?_)
    exact le_iSup₂_of_le (f := fun ν (_ : ν ≠ μ) => H.eigenspace ν) _ (h s).symm le_rfl
  exact hy0 (Submodule.disjoint_def.1 ((Module.End.eigenspaces_iSupIndep H) μ) y
    (Module.End.mem_eigenspace_iff.2 hμ) (hle hy))

/-- **The eigenvectors of `R(diag f)` of eigenvalue `h₀` in `gen f R x` are the multiples of `x`.** -/
theorem eq_smul_of_mem_gen' (v : V) (hv : v ∈ gen f R x)
    (hμ : R (diagonal (fun k => (f k : ℂ))) v = (∑ k, (f k : ℂ) * w k) • v) : ∃ c : ℂ, c • x = v := by
  set H := R (diagonal (fun k => (f k : ℂ)))
  set h0 : ℂ := ∑ k, (f k : ℂ) * w k
  have hle : gen f R x ≤ Submodule.span ℂ {x} ⊔ ⨆ μ, ⨆ (_ : μ ≠ h0), H.eigenspace μ := by
    rw [gen, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    cases l with
    | nil => exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
    | cons p l =>
      apply Submodule.mem_sup_right
      have hne : h0 + (shift f (p :: l) : ℂ) ≠ h0 := by
        intro h
        have h2 : ((shift f (p :: l) : ℤ) : ℂ) = 0 := by linear_combination h
        have h3 := shift_pos p l hl
        have h4 : shift f (p :: l) = 0 := by exact_mod_cast h2
        omega
      exact Submodule.mem_iSup_of_mem (h0 + _) (Submodule.mem_iSup_of_mem hne (word_eigen hR hx _))
  obtain ⟨y, hy, q, hq, rfl⟩ := Submodule.mem_sup.1 (hle hv)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine ⟨c, ?_⟩
  have hx0 : c • x ∈ H.eigenspace h0 := by
    have := word_eigen (f := f) hR hx []
    simp only [word, shift, List.map_nil, List.sum_nil, Int.cast_zero, add_zero] at this
    exact Submodule.smul_mem _ _ this
  have hv0 : c • x + q ∈ H.eigenspace h0 := Module.End.mem_eigenspace_iff.2 hμ
  have hq0 : q ∈ H.eigenspace h0 := by simpa using sub_mem hv0 hx0
  have hq1 : q = 0 := Submodule.disjoint_def.1 ((Module.End.eigenspaces_iSupIndep H) h0) q hq0 hq
  rw [hq1, add_zero]

end Gen

end TheoryLayer.Proofs.HighestWeight
