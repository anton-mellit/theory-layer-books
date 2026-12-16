import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Fix
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Transport
import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Covariant
import TheoryLayer.Proofs.DiscreteSeries.CasimirLemma
import TheoryLayer.Proofs.DiscreteSeries.RealForm

/-!
# The solutions are fixed by the discrete series projector (`Core`)

Untrusted proof code. The proof of the hypothesis `Core` of `TheoryLayer.Proofs.DiscreteSeries.Kernel`, for the gap
`2000 n³`. Let `f` be a solution of the book, `F = Ftr f` its transport to the compact edition's `G = U(diag ε)`,
`L = 2λ` the parameter of `(a | b)` (`lpar`) and `φ = ℓ(F)` for `ℓ` with `ℓ(τ(k) w) = m_Λ(k)` (`IsCoef`). The
theorem `integral_dsKernel_mul_eq` is applied to `φ` and the parameter `l = −L`:

* **Derivatives** (`hasRD_Ftr`). For a smooth function `F'` of the book, `ℓ(Ftr F')` has the complexified right
  derivatives `ℓ(Ftr (R_{E_ab} F'))` in the sense of `HasRD`, where `R_{E_ab}` is the book's complexified right
  derivative (`rd`): the coordinates of `F'` are of class `C¹` on the closed monoid of the matrices of `U(p,q)`
  (`isC1_sc`), the book's right derivatives are those of Mathlib (`hasRDeriv_sc`), and `hasRD_of_isC1` applies to
  the decompositions `E_ab = A + i B` of the book (`rd_spec`). The book's Lie algebra of `U(p,q)` is `𝔲(diag ε)`
  (`lieAlgebra_iff_unitaryLie`). Applied to `f` and to `R_{E_cd} f` (smooth, `isSmooth_rd`).
* **The Casimir eigenvalue**: the Casimir lemma (`casimirLemma`) gives `Σ_ab R_{E_ab} R_{E_ba} f = c(λ) f`, so
  `Ω φ = c(λ) φ`; and `c(−λ) = c(λ)` (`casimirValue_neg`).
* **`K`-highest**: `F` is covariant (`cov_Ftr`) and `τ` has scalar commutant (`isKRep_tau`), so `R_{E_ab} φ =
  −δ_ab Λ_a φ` for `ε_a = ε_b`, `L_a ≤ L_b` (`hasRD_coef_E`); for `l = −L` this is `K`-highest of weight
  `−Λ = (−L).lowestKType` (`lowestKType_neg`).
* **The gap**: `L` has the gap `500 n³ + 500 n³` (`hasLargeGap`), so `−L` has the gap `500 n³`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ IsCovariant IsSolution)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsSmooth)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix toMatrix_add toMatrix_smul complexHom_add complexHom_mul
  complexHom_imag)
open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix)
open TheoryLayer.Proofs.FunctionsOnGroups.Bracket (sc sc_mat matSet isClosedMonoid_matSet lieAlgebra_iff
  hasRDeriv_sc isC1_sc)
open TheoryLayer.Proofs.FunctionsOnGroups.RightCalculus (lieSet)
open TheoryLayer.Proofs.DiscreteSeries.Glue (sgn signMatrix_sgn)
open TheoryLayer.Proofs.DiscreteSeries.Kernel (Ftr ofUS' toMatrix_ofUS' lpar Agap hasLargeGap cov_Ftr continuous_Ftr
  memLp_Ftr isKRep_tau)
open TheoryLayer.Proofs.DiscreteSeries.KernelMath (IsCoef dotCLM)
open TheoryLayer.Proofs.DiscreteSeries.CasimirProof (rd rd_spec isSmooth_rd)
open MeasureTheory Matrix

set_option linter.unusedSectionVars false

attribute [local instance] TheoryLayer.Proofs.DiscreteSeries.Kernel.finiteOfFinite
  TheoryLayer.Proofs.DiscreteSeries.Kernel.fintypeOfFinite

/-- **`c(−λ) = c(λ)`.** -/
theorem casimirValue_neg {n : Type} [Fintype n] {ε : n → ℤˣ} (l : HCParam ε) :
    (-l).casimirValue = l.casimirValue := by
  simp [HCParam.casimirValue, twoRho_neg]

section Book

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))

/-- **The book's Lie algebra of `U(p,q)` is `𝔲(diag ε)`.** -/
theorem lieAlgebra_iff_unitaryLie (X : Idx N p q → Idx N p q → N.C) :
    lieAlgebra (unitaryPQ N p q) X ↔ toMatrix N X ∈ unitaryLie (_root_.signMatrix (sgn p q)) := by
  rw [lieAlgebra_unitaryPQ_iff, signMatrix_sgn, Matrix.star_eq_conjTranspose]
  rfl

include hG hc in
theorem mem_matSet (u : USign (sgn p q)) : (u : Matrix (Idx N p q) (Idx N p q) ℂ) ∈ matSet hG hc :=
  ⟨(ofUS' u : Elem (unitaryPQ N p q)), toMatrix_ofUS' u⟩

include hG hc in
theorem lieSet_of_unitaryLie (Y : unitaryLie (_root_.signMatrix (sgn p q))) : Y.1 ∈ lieSet (matSet hG hc) := by
  have hX : lieAlgebra (unitaryPQ N p q) (ofMatrix N Y.1) :=
    (lieAlgebra_iff_unitaryLie _).2 (by rw [toMatrix_ofMatrix]; exact Y.2)
  have h := (lieAlgebra_iff hG hc _).1 hX
  rwa [toMatrix_ofMatrix] at h

include hG hc in
theorem Ftr_eq_sc {J : Type} (F : Elem (unitaryPQ N p q) → J → N.C) (u : USign (sgn p q)) (v : J) :
    Ftr F u v = sc hG hc F v (u : Matrix (Idx N p q) (Idx N p q) ℂ) := by
  rw [← toMatrix_ofUS' u, sc_mat]
  rfl

include hc hR in
/-- **The complexified right derivatives of `ℓ(Ftr F)`** are `ℓ(Ftr (R_{E_ab} F))`, for a smooth `F`. -/
theorem hasRD_Ftr {J : Type} [Fintype J] {F : Elem (unitaryPQ N p q) → J → N.C} (hF : IsSmooth hG F)
    (ℓ : J → ℂ) :
    HasRD (fun u : USign (sgn p q) => ℓ ⬝ᵥ Ftr F u) (fun a b u => ℓ ⬝ᵥ Ftr (rd hG (elementary a b) F) u) := by
  have hspec := fun a b : Idx N p q => rd_spec hG hR hF (elementary a b)
  choose A hA B hB FA FB hE hFA hFB hrd using hspec
  have hAm : ∀ a b, toMatrix N (A a b) ∈ unitaryLie (_root_.signMatrix (sgn p q)) := fun a b =>
    (lieAlgebra_iff_unitaryLie _).1 (hA a b)
  have hBm : ∀ a b, toMatrix N (B a b) ∈ unitaryLie (_root_.signMatrix (sgn p q)) := fun a b =>
    (lieAlgebra_iff_unitaryLie _).1 (hB a b)
  have hEm : ∀ a b, Matrix.single a b (1 : ℂ) = toMatrix N (A a b) + Complex.I • toMatrix N (B a b) := by
    intro a b
    have h := congrArg (toMatrix N) (hE a b)
    rw [toMatrix_add, toMatrix_smul, complexHom_imag, Equations.toMatrix_elementary'] at h
    convert h using 1
  have hv : ∀ v : J, HasRD (fun u : USign (sgn p q) => sc hG hc F v u)
      (fun a b u => sc hG hc (FA a b) v u + Complex.I * sc hG hc (FB a b) v u) := fun v =>
    hasRD_of_isC1 (isClosedMonoid_matSet hG hc) (mem_matSet hG hc) (lieSet_of_unitaryLie hG hc)
      (isC1_sc hG hc hF v) (fun a b => toMatrix N (A a b)) (fun a b => toMatrix N (B a b)) hAm hBm hEm _ _
      (fun a b => hasRDeriv_sc hG hc (hFA a b) v) (fun a b => hasRDeriv_sc hG hc (hFB a b) v)
  have hsum := HasRD.sum Finset.univ fun v _ => (hv v).const_mul (ℓ v)
  have e1 : (fun u : USign (sgn p q) => ℓ ⬝ᵥ Ftr F u) =
      fun u : USign (sgn p q) => ∑ v ∈ Finset.univ, ℓ v * sc hG hc F v u := by
    funext u
    simp only [dotProduct, Ftr_eq_sc hG hc]
  have e2 : (fun a b (u : USign (sgn p q)) => ℓ ⬝ᵥ Ftr (rd hG (elementary a b) F) u) =
      fun a b (u : USign (sgn p q)) =>
        ∑ v ∈ Finset.univ, ℓ v * (sc hG hc (FA a b) v u + Complex.I * sc hG hc (FB a b) v u) := by
    funext a b u
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hrd a b, ← Ftr_eq_sc hG hc, ← Ftr_eq_sc hG hc]
    simp only [Ftr, complexHom_add, complexHom_mul, complexHom_imag]
  rw [e1, e2]
  exact hsum

end Book

/-- **The hypothesis `Core` holds**: for the gap `2000 n³`, the `ℓ`-coefficient of every solution is fixed by the
discrete series projector of `−λ`. -/
theorem core : TheoryLayer.Proofs.DiscreteSeries.Kernel.Core := by
  intro _ N p q _ _ _ hp hq JA JB _ _ A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR w ℓ hcoef f hf x
  obtain ⟨hsm, hsq, hcov, hsat⟩ := hf
  set L := lpar hp hq a b with hLdef
  -- the gap
  have hgL : L.HasLargeGap (Agap N p q) := hasLargeGap hp hq a b ha hb hgap
  have hg0 : (-L).HasLargeGap 0 := HCParam.HasGap.mono (HCParam.HasGap.neg hgL) (by
    unfold gapThreshold Agap
    push_cast
    have : (0 : ℝ) ≤ 500 * (Fintype.card (Idx N p q) : ℝ) ^ 3 := by positivity
    linarith)
  have hne : Nonempty (Idx N p q) := by
    have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp; rwa [map_zero] at this
    have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq; rwa [map_zero] at this
    have hcard := BookParam.card_idx (N := N) (p := p) (q := q) hp hq
    refine Fintype.card_pos_iff.1 ?_
    omega
  -- the function and its derivatives
  set φ : USign (sgn p q) → ℂ := fun u => ℓ ⬝ᵥ Ftr f u with hφdef
  have hφc : Continuous φ := continuous_const.dotProduct (continuous_Ftr hG hc hsq.1)
  have hφ : MemLp φ 2 volume := by
    have := (dotCLM ℓ).comp_memLp' (memLp_Ftr hG hc hsq)
    simpa [dotCLM, Function.comp_def] using this
  have hD := hasRD_Ftr hG hc hR hsm ℓ
  have hD2 : ∀ c d : Idx N p q, HasRD (fun u : USign (sgn p q) => ℓ ⬝ᵥ Ftr (rd hG (elementary c d) f) u)
      (fun a' b' u => ℓ ⬝ᵥ Ftr (rd hG (elementary a' b') (rd hG (elementary c d) f)) u) := fun c d =>
    hasRD_Ftr hG hc hR (isSmooth_rd hG hc hR hsm (elementary c d)) ℓ
  -- the Casimir eigenvalue
  have hΩ : ∀ g : USign (sgn p q), ∑ a', ∑ b', ℓ ⬝ᵥ Ftr (rd hG (elementary a' b') (rd hG (elementary b' a') f)) g =
      (L.casimirValue : ℂ) * φ g := by
    intro g
    have hC := Casimir.casimirLemma N p q hp hq JA JB A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR f hsm hcov
      hsat (fun r s => rd hG (elementary s r) f) (fun r s => rd hG (elementary r s) (rd hG (elementary s r) f))
      (fun r s => rd_spec hG hR hsm _) (fun r s => rd_spec hG hR (isSmooth_rd hG hc hR hsm _) _) (ofUS' g)
    have hC' : ∀ v, ∑ r, ∑ s, complexHom N (rd hG (elementary r s) (rd hG (elementary s r) f) (ofUS' g) v) =
        (L.casimirValue : ℂ) * complexHom N (f (ofUS' g) v) := fun v => by
      convert hC v using 1
    have hswap : ∀ X : Idx N p q → Idx N p q → Pair JA JB → ℂ,
        ∑ a', ∑ b', ∑ v, ℓ v * X a' b' v = ∑ v, ℓ v * ∑ a', ∑ b', X a' b' v := by
      intro X
      calc ∑ a', ∑ b', ∑ v, ℓ v * X a' b' v = ∑ a', ∑ v, ∑ b', ℓ v * X a' b' v :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v, ∑ a', ∑ b', ℓ v * X a' b' v := Finset.sum_comm
        _ = ∑ v, ℓ v * ∑ a', ∑ b', X a' b' v := by simp only [Finset.mul_sum]
    simp only [hφdef, dotProduct, Ftr]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hC' v]
    ring
  have hκ : (-L).casimirValue ≤ L.casimirValue := (casimirValue_neg L).le
  -- right `K`-highest of weight `−Λ`
  have hτ := isKRep_tau hp hq A B hA hB ha hb hAi hAw hBi hBw
  have hK : ∀ a' b', sgn p q a' = sgn p q b' → (-L) b' ≤ (-L) a' → ∀ g,
      ℓ ⬝ᵥ Ftr (rd hG (elementary a' b') f) g = (if a' = b' then ((-L).lowestKType a' : ℂ) else 0) * φ g := by
    intro a' b' hab hl g
    have hL : L a' ≤ L b' := by simpa using hl
    rw [hasRD_coef_E hgL hτ hcoef (cov_Ftr hp hq A B hcov) hD hab hL g, lowestKType_neg hgL]
    split_ifs <;> simp [hφdef]
  exact integral_dsKernel_mul_eq hg0 hφc hφ hD hD2 hΩ hκ hK x

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
