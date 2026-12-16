import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Calculus
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.SecondOrder
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Omega
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Interpolation
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Identity
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Blocks
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.PairTrick
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Main

/-!
# The Casimir lemma for `U(p,q)`: all solutions have the Casimir eigenvalue of a reference solution

Untrusted proof code. This folder proves the main step of the Casimir lemma (`CasimirLemma` of `Casimir.lean`):

**Theorem** (`casimir_of_reference` in `CasimirProof/Main.lean`). Let `p, q ≥ 1`, let `A`, `B` be irreducible
representations of `U(p)`, `U(q)` of the book with highest weights `a`, `b` such that every `x_i = a_i + p + 1 − 2i`
and every `y_j = b_j + q + 1 − 2j` differ by at least `2`, and let `f`, `f₀ : U(p,q) → A ⊗ B` be smooth covariant
functions satisfying the equations of the book `DiscreteSeries`. If `f₀` is not identically `0` and
`Ω f₀ = c₀ f₀` for the Casimir operator `Ω = Σ_{r,s} R_{E_rs} R_{E_sr}` (complexified right derivatives), then
`Ω f = c₀ f`. So the Casimir eigenvalue of all solutions is the one of a single non-zero solution.

Notation. `F̂` is a function `F : U(p,q) → A ⊗ B` with values in Mathlib's complex numbers; `R_Z F` is the
complexified right derivative; `E_{i j̄}`, `E_{j̄ i}` are the elementary matrices with `i` in the first block and
`j̄ = p + j` in the second; `𝔸 = (dA(E_ik))`, `𝔹 = (dB(E_jl))` are the matrices of the generators (`gen`), over the
endomorphisms of `ℂ^JA`, `ℂ^JB`; `S ⊗ T` is the tensor product of an endomorphism of `ℂ^JA` and one of `ℂ^JB`. For a
matrix `X` over `End(ℂ^JA)` and a matrix `Y` over `End(ℂ^JB)`:
`Nplus X Y F = Σ (X i i' ⊗ Y j j') (R_{E_{i j̄}} R_{E_{j̄' i'}} F)^` and
`Nminus X Y F = Σ (X i i' ⊗ Y j j') (R_{E_{j̄ i}} R_{E_{i' j̄'}} F)^` (sums over `i, i', j, j'`).

The files, in the order of the proof:

* `Calculus.lean`: the derivative `rd hG Z F = R_Z F` of a smooth function on a closed real form (a chosen
  complexified right derivative; it is unique, smooth, and is the book's); constant matrices commute with derivatives
  (`rd_linear`, `rd_const`); the commutator `R_Z R_W − R_W R_Z = R_{[Z, W]}` (`rd_bracket`).
* `SecondOrder.lean`: `Nplus`, `Nminus` (bilinear in `X`, `Y`); if `box X Y (H₊ F(g))^ = 0` for all `g` then
  `Nplus X Y F = 0`, and the same for `H₋` and `Nminus`; **Step 1**:
  `Nminus X Y F = Nplus Xᵀ Yᵀ F + Z(X, Y) F̂` for a covariant `F`, with
  `Z(X, Y) = tr(X 𝔸) ⊗ tr Y − tr X ⊗ tr(Y 𝔹ᵀ)`, a scalar for polynomials `X = φ(𝔸)`, `Y = ψ(𝔹ᵀ)`.
* `Omega.lean`: **Step 7**: `Ω F = (cas(a) + cas(b)) F̂ + Nplus 1 1 F + Nminus 1 1 F`, hence
  `Ω F = κ₀ F̂ + 2 Nminus 1 1 F` with a complex number `κ₀` depending only on `A`, `B`.
* `Interpolation.lean` (Mathlib): **Step 3**, the divided difference of `Π_s (X − ν_s)` in the Lagrange basis:
  `divDiff c z = Σ_s Π_{s' ≠ s} (z − ν_s') L_s`.
* `Identity.lean`: **Steps 2–4**: the crossing identity for functions,
  `Σ_{i,j} Π_{i' ≠ i} (z − l_i' − p) Π_{j' ≠ j} (t − m_j' − 1) Nminus (minusProj_i) (plusProj_j) F`
  `= Σ_{k,l} Π_{k' ≠ k} (z − l_k' − 1 − p) Π_{l' ≠ l} (t − m_l') Nplus (plusProj_k) (minusProj_l) F + ζ(z,t) F̂`,
  and the vanishing of `Nminus (minusProj_i) (plusProj_j) F` for `y_j < x_i` and of
  `Nplus (plusProj_k) (minusProj_l) F` for `x_k < y_l`, for `F` satisfying the equations.
* `Blocks.lean`: **Step 5**: the blocks of equal rows of a dominant weight, the bijection between the last rows and
  the first rows of the blocks, and the gap condition on blocks.
* `PairTrick.lean` (Mathlib and `Staircase.lean`): **Step 6**, the staircase lemma for two families with a common
  inhomogeneous term `ζ φ`, `ζ φ₀`.
* `Main.lean`: Steps 5 and 6 assembled (`Nminus 1 1 f = c f̂`, `Nminus 1 1 f₀ = c f̂₀` with the same `c`), and the
  theorem.
-/
