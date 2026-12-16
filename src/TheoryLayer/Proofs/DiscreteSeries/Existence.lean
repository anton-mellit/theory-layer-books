import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Equations
import TheoryLayer.Proofs.DiscreteSeries.OldStatements

/-!
# Existence of a solution for the gap `16 n²`

Untrusted proof code. Let `p, q ≥ 1`, `(a | b)` dominant with the gap condition for the gap `16 n²`, and `A`, `B`
irreducible with highest weights `a`, `b`.

* the Harish-Chandra parameter `λ` of `(a | b)` (`l = 2λ`, `BookParam`, `Param`): `s = (x | y) = λ + ρ(λ)`; its
  lowest `K`-type is `(a | b)`, and its gap is `8 n²` (half the gap of `s`);
* `ψ`: the Flensted-Jensen function of the compact edition for `λ`, on the matrices near `U(p,q)`;
* `f(g) = ∫_K conj(ψ(g k)) (A(k_p) ⊗ B(k_q)) w dk` (`Construction.fB`), for a vector `w` with `f(1) ≠ 0`.

Then `f` is smooth (`Smooth`: the restriction of a smooth function on an open set of matrices), covariant (invariance
of the Haar measure of `K`), square integrable (`|ψ(g)| ≤ (2/‖g‖)^c` with `c = 4n² + 1`, and the integration lemma of
the compact edition, `L2`), non-zero (the Schur models of `A` and `B` give a coefficient of `A ⊗ B` equal to
`ψ|_K = m_Λ`, whose norm is positive), and satisfies the equations (`Equations`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Construction

/-- **Existence for a large gap.** -/
theorem existsForLargeGap [TheoryLayer.DiscreteSeries.Claims1] : Old.ExistsForLargeGap := by
  intro N p q _ _ _ hp hq a b ha hb hgap JA JB _ _ A B hA hB hAi hAw hBi hBw hG hc hR
  set l : HCParam (sgn p q) := Param.param (BookParam.sval hp hq a b)
  have hgl := BookParam.hasGap_sval hp hq a b ha hb hgap
  have hΛ := BookParam.lowestKType_sval hp hq a b ha hb hgap
  have hcard := BookParam.card_idx (N := N) (p := p) (q := q) hp hq
  have hp' : (0 : N.Z) < p := hp
  have hq' : (0 : N.Z) < q := hq
  have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp'; rwa [map_zero] at this
  have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq'; rwa [map_zero] at this
  have hch : ((4 * Fintype.card (TheoryLayer.DiscreteSeries.Idx N p q) ^ 2 + 1 : ℕ) : ℝ) ≤
      (((16 * (intEquiv N.Z p + intEquiv N.Z q) ^ 2 : ℤ) : ℝ) / 2) := by
    have h1 : ((4 * Fintype.card (TheoryLayer.DiscreteSeries.Idx N p q) ^ 2 + 1 : ℕ) : ℤ) ≤
        8 * (intEquiv N.Z p + intEquiv N.Z q) ^ 2 := by
      push_cast; rw [hcard]; nlinarith
    have h2 : (((4 * Fintype.card (TheoryLayer.DiscreteSeries.Idx N p q) ^ 2 + 1 : ℕ) : ℤ) : ℝ) ≤
        ((8 * (intEquiv N.Z p + intEquiv N.Z q) ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  obtain ⟨w, hw⟩ := exists_fB_ne_zero hp hq A B l hA hB ha hb hAi hAw hBi hBw hgl hΛ
  exact ⟨fB hp hq A B l w, isSmooth_fB hp hq A B l hA hB w hG hc, hw,
    isSquareIntegrable_fB hp hq A B l hA hB w hgl hch hG hc, isCovariant_fB hp hq A B l hA hB w,
    Equations.satisfiesEquations_fB hp hq A B hA hB a b ha hb hgap w hG hc hR⟩

end TheoryLayer.Proofs.DiscreteSeries
