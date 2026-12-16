import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Smear
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Bump
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Derivatives
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Highest
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Fix
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Transport
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Covariant
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Solutions
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Conclusion

/-!
# The solutions lie in the discrete series: the proof of `Core`

Untrusted proof code. The hypothesis `Core` of `TheoryLayer.Proofs.DiscreteSeries.Kernel` holds (`core`), hence the
conjectures `KernelExistsUnique` (`kernelExistsUnique`) and `ReproducingFormula` (`reproducingFormula`) of the book
`TheoryLayer.Drafts.DiscreteSeries`, for the gap `2000 n³`.

On the compact edition's `G = U(diag ε)` with `K = G ∩ U(n)`, let `l = 2λ` have the gap `500 n³`. A continuous
square integrable `φ` on `G` which is right `K`-highest of weight `l.lowestKType` and satisfies `Ω φ = κ φ` with
`κ ≥ |λ|² − |ρ|²` (pointwise, with complexified right derivatives in the sense of `HasRD`) is fixed by the discrete
series projector: `∫ e_λ(y) φ(x y) dy = φ(x)` (`integral_dsKernel_mul_eq`).

* `Smear.lean`: smears `smear φ α(g) = ∫ α(y⁻¹) φ(g y) dy` by bumps are in `L²`, and the derivatives of bumps act
  on them as the derived action of the right regular representation (`isDerivedAction`).
* `Bump.lean`: an approximate identity `α_j` invariant under conjugation by `K` (`abump`, `tendsto_abump`).
* `Derivatives.lean`: complexified right derivatives in coordinates (`HasRD`), and of weighted smears
  (`HasRD.wsmear`), by differentiation under the integral sign.
* `Highest.lean`: `K`-highest vectors and the Casimir eigenvalue pass to smears (`smear_E_eq`, `smear_casimir`).
* `Fix.lean`: the rigidity theorem of the compact edition (`integratedRep_fix_of_isKHighest`) for the smears, and the
  limit `j → ∞` (`integral_dsKernel_mul_eq`).
* `Transport.lean`, `Covariant.lean`, `Solutions.lean`: the hypotheses for `φ = ℓ(Ftr f)`, `f` a solution of the
  book, with `l = −lpar`: the derivatives from the book's smoothness, the Casimir lemma, and `K`-highest from the
  covariance and the coefficient `ℓ(τ(k) w) = m_Λ(k)`.
* `Conclusion.lean`: `KernelExistsUnique` and `ReproducingFormula`.
-/
