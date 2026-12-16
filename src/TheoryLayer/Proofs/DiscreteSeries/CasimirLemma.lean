import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Casimir
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Reference

/-!
# The Casimir lemma for `U(p,q)`

Untrusted proof code. **Theorem** (`casimirLemma`, the statement `CasimirLemma` of `Casimir.lean`). Let `p, q ≥ 1`,
let `A`, `B` be irreducible representations of `U(p)`, `U(q)` with highest weights `a`, `b` satisfying the gap
condition with the gap `2000 n³` (`n = p + q`), and let `f : U(p,q) → A ⊗ B` be a smooth covariant function
satisfying the equations of the book `DiscreteSeries`. Then `Ω f = c(λ) f` for the Casimir operator
`Ω = Σ_{r,s} R_{E_rs} R_{E_sr}` (complexified right derivatives), where `l = 2λ` is the parameter of `(a | b)` and
`c(λ) = |λ|² − |ρ|²` (`HCParam.casimirValue l`).

Proof. The reference solution is the function of the existence proof, `f₀ = fB(g) = ∫_K conj(ψ(g k)) τ(k) w dk`
for the parameter `l`, with `w` such that `f₀ ≠ 0` (`exists_fB_ne_zero`). It is smooth, covariant and satisfies the
equations (`Kernel.isSolution_fB`), and `Ω f₀ = c(λ) f₀` (`casimir_fB` of `CasimirProof/Reference.lean`, from the
Casimir eigenvalue of `ψ` in the compact edition). The gap `2000 n³` is at least `2`, so every solution has the
Casimir eigenvalue of `f₀` (`casimir_of_reference'` of `CasimirProof/Main.lean`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Casimir

open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.DiscreteSeries.Kernel (lpar hasLargeGap lowestKType_eq isSolution_fB hasGap_mono reproGap_eq)
open TheoryLayer.Proofs.DiscreteSeries.Construction (fB exists_fB_ne_zero)
open TheoryLayer.Proofs.DiscreteSeries.CasimirProof (casimir_of_reference' exists_ne_zero_of_ne casimir_fB)

/-- **The Casimir lemma.** -/
theorem casimirLemma : CasimirLemma := by
  intro _ N p q _ _ _ hp hq JA JB _ _ A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR f hf hcov hsat
  have hgl := hasLargeGap hp hq a b ha hb hgap
  have hΛ := lowestKType_eq hp hq a b ha hb hgap
  obtain ⟨w, hw⟩ := exists_fB_ne_zero hp hq A B (lpar hp hq a b) hA hB ha hb hAi hAw hBi hBw hgl hΛ
  obtain ⟨hf₀, -, hcov₀, hsat₀⟩ := isSolution_fB hp hq A B a b hG hc hR ha hb hgap hA hB w
  have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp; rwa [map_zero] at this
  have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq; rwa [map_zero] at this
  have hgap2 : TheoryLayer.DiscreteSeries.HasGap (1 + 1) a b := hasGap_mono a b (by
    rw [reproGap_eq, map_add, map_one]
    nlinarith [sq_nonneg (intEquiv N.Z p + intEquiv N.Z q)]) hgap
  exact casimir_of_reference' hp hq hgap2 hA hB hAi hAw hBi hBw hG hc hR hf hf₀ hcov hcov₀ hsat hsat₀
    (exists_ne_zero_of_ne hw) _ fun D₁ D₂ h₁ h₂ g x =>
      casimir_fB hG hR hp hq A B hA hB (lpar hp hq a b) w hc D₁ D₂ h₁ h₂ g x

end TheoryLayer.Proofs.DiscreteSeries.Casimir
