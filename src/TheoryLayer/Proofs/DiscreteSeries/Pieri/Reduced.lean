import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Existence

/-!
# The reduced crossing identity

Untrusted proof code. Pure linear algebra.

Let `(M, E, v, a)` be a unitary highest weight module of `gl_p` (`IsUnitaryHW`), `𝔸 = (E_ij)`, `l_k = a_k − rank k`,

  `c⁺ = Π_{k : IsPlus a k} (X − (l_k + 1))` (`cPlus a`),   `c⁻ = Π_{i : IsMinus a i} (X − (l_i + p))` (`cMinus a`).

By `Spectrum.lean` and `Existence.lean` the eigenvalues of `act 𝔸ᵀ` are exactly the `l_k + 1` with `IsPlus a k`, and
the eigenvalues of `act 𝔸` are exactly the `l_i + p` with `IsMinus a i` (`eigs_transpose_eq`, `eigs_eq`); these
numbers are pairwise distinct because `l` is strictly decreasing. Hence `c⁺`, `c⁻` are the polynomials `specPoly` of
`Counting.lean`, and the transposition map `L⁺` (`φ(𝔸)ᵀ = (L⁺φ)(𝔸ᵀ)`) satisfies `L⁺c⁻ = c⁺` (`Lplus_cMinus`).

**Theorem (T9, `reduced_crossing`).** For every `z ∈ ℂ`, with `q⁻_z = (c⁻(z) − c⁻)/(z − X)` and
`q⁺_u = (c⁺(u) − c⁺)/(u − X)` the divided differences (`Crossing.divDiff`):

  `q⁻_z(𝔸)ᵀ = q⁺_{z−p}(𝔸ᵀ)`.

Proof: `q⁻_z(𝔸)ᵀ = (L⁺q⁻_z)(𝔸ᵀ)`, and `L⁺` maps the divided difference of `c⁻` at `z` to the divided difference of
`L⁺c⁻ = c⁺` at `z − p` (`transMap_divDiff`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial
open scoped InnerProductSpace

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

/-- The eigenvalues of `act 𝔸ᵀ` are exactly the `l_k + 1` with `IsPlus a k`. -/
theorem eigs_transpose_eq (h : IsUnitaryHW E v a) :
    eigs (act (of E)ᵀ) = (Finset.univ.filter (IsPlus a)).image fun k => (ell a k : ℂ) + 1 := by
  ext z
  simp only [mem_eigs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hz
    obtain ⟨k, hk, rfl⟩ := spectrum_plus h z hz
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact hasEigenvalue_plus h k hk

/-- The eigenvalues of `act 𝔸` are exactly the `l_i + p` with `IsMinus a i`. -/
theorem eigs_eq (h : IsUnitaryHW E v a) :
    eigs (act (of E)) = (Finset.univ.filter (IsMinus a)).image fun i => (ell a i : ℂ) + Fintype.card n := by
  ext z
  simp only [mem_eigs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hz
    obtain ⟨i, hi, rfl⟩ := spectrum_minus h z hz
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact hasEigenvalue_minus h i hi

/-- `c⁺` is the product of `X − λ` over the eigenvalues `λ` of `act 𝔸ᵀ`. -/
theorem specPoly_transpose_eq (h : IsUnitaryHW E v a) : specPoly (act (of E)ᵀ) = cPlus a := by
  have ha : ∀ i j : n, i ≤ j → a j ≤ a i := fun i j hij => h.antitone hij
  rw [specPoly, eigs_transpose_eq h, cPlus, Finset.prod_image]
  intro i _ j _ hij
  exact ell_injective ha (by simpa using hij)

/-- `c⁻` is the product of `X − μ` over the eigenvalues `μ` of `act 𝔸`. -/
theorem specPoly_eq (h : IsUnitaryHW E v a) : specPoly (act (of E)) = cMinus a := by
  have ha : ∀ i j : n, i ≤ j → a j ≤ a i := fun i j hij => h.antitone hij
  rw [specPoly, eigs_eq h, cMinus, Finset.prod_image]
  intro i _ j _ hij
  exact ell_injective ha (by simpa using hij)

/-- `L⁺c⁻ = c⁺`: the transposition map `L⁺` (`φ(𝔸)ᵀ = (L⁺φ)(𝔸ᵀ)`) maps `c⁻` to `c⁺`. -/
theorem Lplus_cMinus (h : IsUnitaryHW E v a) : Lplus h (cMinus a) = cPlus a := by
  rw [← specPoly_eq h, Lplus_specPoly h, specPoly_transpose_eq h]

/-- **T9, the reduced crossing identity**: `q⁻_z(𝔸)ᵀ = q⁺_{z−p}(𝔸ᵀ)` for the divided differences `q⁻_z` of `c⁻` at
`z` and `q⁺_{z−p}` of `c⁺` at `z − p`. -/
theorem reduced_crossing (h : IsUnitaryHW E v a) (z : ℂ) :
    (aeval (of E) (Crossing.divDiff (cMinus a) z))ᵀ =
      aeval (of E)ᵀ (Crossing.divDiff (cPlus a) (z - Fintype.card n)) := by
  rw [transpose_aeval h, Lplus, transMap_divDiff, ← Lplus, Lplus_cMinus h]

/-- The scalar form of the reduced crossing identity: with `G = q⁻_z(𝔸)`,
`(z − p) Gᵀ − 𝔸ᵀ Gᵀ = c⁺(z − p)`. -/
theorem reduced_crossing_scalar (h : IsUnitaryHW E v a) (z : ℂ) :
    (z - Fintype.card n) • (aeval (of E) (Crossing.divDiff (cMinus a) z))ᵀ -
        (of E)ᵀ * (aeval (of E) (Crossing.divDiff (cMinus a) z))ᵀ =
      (cPlus a).eval (z - Fintype.card n) • (1 : Matrix n n (Module.End ℂ M)) := by
  rw [reduced_crossing h, Crossing.mul_aeval_divDiff, aeval_transpose_cPlus h]
  abel

end TheoryLayer.Proofs.DiscreteSeries.Pieri
