import TheoryLayer.Proofs.DiscreteSeries.Pieri.Module
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Spectrum
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Transposition
import TheoryLayer.Proofs.DiscreteSeries.Pieri.SubBlock
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Counting
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Existence
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Reduced
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Example

/-!
# The Pieri decomposition of `M ⊗ V` and `M ⊗ V*` for unitary highest weight modules of `gl_p`

Untrusted proof code. Pure linear algebra, Mathlib only (plus `Crossing.lean` and the `sl₂` lemma of
`HighestWeight/Weights.lean`).

Let `M` be a finite-dimensional unitary highest weight module of `gl_p` with generators `E_ij`, highest weight
vector `v` and integral highest weight `a` (`IsUnitaryHW E v a`); `𝔸 = (E_ij)` is the matrix of generators,
`l_k = a_k − rank k`. The operators `act 𝔸ᵀ` on `M ⊗ V` and `act 𝔸` on `M ⊗ V*` (both realised on `n → M`) commute
with `gl_p` and are self-adjoint. The files of this folder prove:

* `Module.lean` (T1–T3): `a` is weakly decreasing; the highest weight vector is unique up to scalars; Schur's
  lemma; the value `cas(a)` of the Casimir.
* `Spectrum.lean` (T4–T7): the two gl-families on `n → M`, their Casimirs; the eigenvalues of `act 𝔸ᵀ` are among
  the `l_k + 1` with `a_k < a_j` for all `j < k` (`IsPlus a k`: a box may be added in row `k`), those of `act 𝔸` among
  the `l_i + p` with `a_j < a_i` for all `j > i` (`IsMinus a i`: a box may be removed from row `i`); the
  characteristic identities `c⁺(𝔸ᵀ) = 0`, `c⁻(𝔸) = 0`.
* `Transposition.lean`, `Counting.lean`: the transpose of a polynomial in `𝔸` is a polynomial in `𝔸ᵀ` of the same
  degree, and conversely; hence the two spectra have the same size and satisfy a sum rule.
* `SubBlock.lean`, `Existence.lean` (T8): every allowed eigenvalue occurs (induction on `p` through the sub-blocks of
  the first rows and of the last rows).
* `Reduced.lean` (T9): the reduced crossing identity `q⁻_z(𝔸)ᵀ = q⁺_{z−p}(𝔸ᵀ)` for the divided differences of `c⁻`
  and `c⁺`.
* `Example.lean`: the standard module `ℂⁿ` is a unitary highest weight module, so the notion is not empty.
-/
