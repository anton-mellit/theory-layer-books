import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Omega
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Identity
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Blocks
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.PairTrick

/-!
# The Casimir eigenvalue of a solution is that of a reference solution

Untrusted proof code. Notation of `SecondOrder.lean` and `Identity.lean`. `A`, `B` are irreducible representations
of `U(p)`, `U(q)` with highest weights `a`, `b` satisfying the gap condition `|x_i − y_j| ≥ 2` (`HasGap (1 + 1) a b`),
and `f`, `f₀ : U(p,q) → A ⊗ B` are smooth covariant functions satisfying the equations of the book `DiscreteSeries`.

* **Steps 5 and 6** (`exists_Nminus_one_one_eq`): there is one complex number `c` with `Nminus 1 1 f = c f̂` and
  `Nminus 1 1 f₀ = c f̂₀`. Let `I` be the set of the rows of `a` which may lose a box (the last rows of the blocks of
  `a`), `J` the set of the rows of `b` which may receive a box (the first rows of the blocks of `b`),
  `w_ij = Nminus (minusProj_i) (plusProj_j) F` and `u_ij = Nplus (plusProj_{first i}) (minusProj_{last j}) F`, where
  `first i` is the first row of the block of `i` and `last j` the last row of the block of `j` (`blockEquiv`). The
  crossing identity (`crossing_identity`) is the assumption of the staircase lemma for the nodes
  `ξ⁻_i = l_i + p`, `ξ⁺_i = l_{first i} + 1 + p`, `η⁺_j = m_j + 1`, `η⁻_j = m_{last j}` and the numbers `x_i`, `y_j`,
  up to the term `ζ F̂` with the same `ζ` for `f` and `f₀`. The nodes are distinct because `l` is strictly
  decreasing and `l_k + 1 ≠ l_i` for a row `i` which may lose a box (`ell_add_one_ne`); `w_ij = 0` for `y_j < x_i`
  and `u_ij = 0` for `x_i < y_j` by the equations (Step 4) and the gap condition on blocks
  (`rowX_lt_rowY_of_block`). The pair trick (`pair_trick`) gives `Σ w_ij = c F̂` for `F = f, f₀` with the same `c`,
  and `Σ_{i,j} w_ij = Nminus 1 1 F` because the projectors sum to `1`.
* **The Casimir** (`exists_Omega_eq`): `Ω f = κ f̂` and `Ω f₀ = κ f̂₀` for one complex number `κ`
  (`Omega_eq_Nminus`: `Ω F = κ₀ F̂ + 2 Nminus 1 1 F`).
* **The conclusion** (`casimir_of_reference`): if `f₀` is not identically `0` and the Casimir sum of `f₀`, for some
  families of derivatives in the form of `CasimirLemma`, is `c₀ f̂₀`, then for all families of derivatives of `f`
  the Casimir sum of `f` is `c₀ f̂`. `casimir_of_reference'` is the same with the assumption on `f₀` for all
  families of derivatives. `exists_ne_zero_of_ne` gives the non-zero value of `f₀` from `¬ f₀ = (fun _ => zero N)`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ IsCovariant rowX rowY HasGap SatisfiesEquations)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsSmooth IsComplexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective)
open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.PieriBridge
open TheoryLayer.Proofs.DiscreteSeries.Pieri (IsPlus IsMinus ell ell_injective)
open Matrix Finset

set_option linter.unusedSectionVars false

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  {A : Un N p → JA → JA → N.C} {B : Un N q → JB → JB → N.C} {a : Weight N p} {b : Weight N q}
  (hgap : HasGap (1 + 1) a b) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B)
  (hAi : IsIrreducible N A) (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B)
  (hBw : HasHighestWeight B hB b) (hG : IsMatrixGroup (unitaryPQ N p q))
  (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  {f f₀ : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hf : IsSmooth hG f) (hf₀ : IsSmooth hG f₀)
  (hcov : IsCovariant A B f) (hcov₀ : IsCovariant A B f₀) (hsat : SatisfiesEquations hG hc hR a b A B f hf)
  (hsat₀ : SatisfiesEquations hG hc hR a b A B f₀ hf₀)

include hgap hAi hAw hBi hBw hcov hcov₀ hsat hsat₀ in
/-- **Steps 5 and 6.** For two smooth covariant functions `f`, `f₀` satisfying the equations, under the gap
condition with gap `2`: there is one complex number `c` with `Nminus 1 1 f = c f̂` and `Nminus 1 1 f₀ = c f̂₀`. -/
theorem exists_Nminus_one_one_eq :
    ∃ c : ℂ, Nminus hp hq hG f 1 1 = c • hat f ∧ Nminus hp hq hG f₀ 1 1 = c • hat f₀ := by
  have haA : ∀ i j : Index N p, i ≤ j → wtZ a j ≤ wtZ a i := fun i j hij => gen_antitone hA hAi hAw hij
  have haB : ∀ i j : Index N q, i ≤ j → wtZ b j ≤ wtZ b i := fun i j hij => gen_antitone hB hBi hBw hij
  -- the first rows of the blocks of `a`, the last rows of the blocks of `b`
  obtain ⟨eA, heA⟩ : ∃ e : {i // IsMinus (wtZ a) i} ≃ {k // IsPlus (wtZ a) k},
      ∀ i, wtZ a (e i).1 = wtZ a i.1 := ⟨blockEquiv haA, apply_blockEquiv haA⟩
  obtain ⟨eB, heB⟩ : ∃ e : {j // IsPlus (wtZ b) j} ≃ {l // IsMinus (wtZ b) l},
      ∀ j, wtZ b (e j).1 = wtZ b j.1 := ⟨(blockEquiv haB).symm, apply_blockEquiv_symm haB⟩
  -- the nodes are distinct
  have hξm : Function.Injective fun i : {i // IsMinus (wtZ a) i} =>
      (ell (wtZ a) i.1 : ℂ) + Fintype.card (Index N p) :=
    fun i i' h => Subtype.ext (ell_injective haA (by simpa using h))
  have hξp : Function.Injective fun i : {i // IsMinus (wtZ a) i} =>
      (ell (wtZ a) (eA i).1 : ℂ) + 1 + Fintype.card (Index N p) :=
    fun i i' h => eA.injective (Subtype.ext (ell_injective haA (by simpa using h)))
  have hξ : ∀ i i' : {i // IsMinus (wtZ a) i}, (ell (wtZ a) i.1 : ℂ) + Fintype.card (Index N p) ≠
      (ell (wtZ a) (eA i').1 : ℂ) + 1 + Fintype.card (Index N p) := by
    intro i i' h
    have h1 : (ell (wtZ a) (eA i').1 : ℂ) + 1 = (ell (wtZ a) i.1 : ℂ) := by linear_combination -h
    exact ell_add_one_ne haA (eA i').1 i.2 (by exact_mod_cast h1)
  have hηp : Function.Injective fun j : {j // IsPlus (wtZ b) j} => (ell (wtZ b) j.1 : ℂ) + 1 :=
    fun j j' h => Subtype.ext (ell_injective haB (by simpa using h))
  have hηm : Function.Injective fun j : {j // IsPlus (wtZ b) j} => (ell (wtZ b) (eB j).1 : ℂ) :=
    fun j j' h => eB.injective (Subtype.ext (ell_injective haB (by simpa using h)))
  have hη : ∀ j j' : {j // IsPlus (wtZ b) j}, (ell (wtZ b) j.1 : ℂ) + 1 ≠ (ell (wtZ b) (eB j').1 : ℂ) := by
    intro j j' h
    exact ell_add_one_ne haB j.1 (eB j').2 (by exact_mod_cast h)
  -- the supports are complementary
  have hxy : ∀ (i : {i // IsMinus (wtZ a) i}) (j : {j // IsPlus (wtZ b) j}),
      ((intEquiv N.Z (rowX a i.1) : ℤ) : ℝ) ≠ ((intEquiv N.Z (rowY b j.1) : ℤ) : ℝ) :=
    fun i j h => rowX_ne_rowY hgap i.1 j.1 ((intEquiv N.Z).injective (by exact_mod_cast h))
  have hw : ∀ {F : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hF : IsSmooth hG F),
      SatisfiesEquations hG hc hR a b A B F hF → ∀ (i : {i // IsMinus (wtZ a) i}) (j : {j // IsPlus (wtZ b) j}),
      ((intEquiv N.Z (rowY b j.1) : ℤ) : ℝ) < ((intEquiv N.Z (rowX a i.1) : ℤ) : ℝ) →
      Nminus hp hq hG F (minusProj (gen A) (wtZ a) i.1) (plusProj (gen B) (wtZ b) j.1) = 0 :=
    fun hF hs i j hij => Nminus_proj_eq_zero hp hq hG hc hR hA hB hAi hAw hBi hBw hF hs i.1 j.1
      ((map_lt_map_iff (intEquiv N.Z)).1 (by exact_mod_cast hij))
  have hu : ∀ {F : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hF : IsSmooth hG F),
      SatisfiesEquations hG hc hR a b A B F hF → ∀ (i : {i // IsMinus (wtZ a) i}) (j : {j // IsPlus (wtZ b) j}),
      ((intEquiv N.Z (rowX a i.1) : ℤ) : ℝ) < ((intEquiv N.Z (rowY b j.1) : ℤ) : ℝ) →
      Nplus hp hq hG F (plusProj (gen A) (wtZ a) (eA i).1) (minusProj (gen B) (wtZ b) (eB j).1) = 0 :=
    fun hF hs i j hij => Nplus_proj_eq_zero hp hq hG hc hR hA hB hAi hAw hBi hBw hF hs (eA i).1 (eB j).1
      (rowX_lt_rowY_of_block haA haB hgap (heA i) (heB j)
        ((map_lt_map_iff (intEquiv N.Z)).1 (by exact_mod_cast hij)))
  -- the staircase lemma for the pair
  obtain ⟨c, h1, h2⟩ := pair_trick hξm hξp hξ hηp hηm hη hxy (hat f) (hat f₀) (hw hf hsat) (hw hf₀ hsat₀)
    (hu hf hsat) (hu hf₀ hsat₀) fun z t => by
      obtain ⟨ζ, hζ⟩ := crossing_identity hp hq hG hc hR hA hB hAi hAw hBi hBw eA eB z t
      exact ⟨ζ, hζ f hcov hf, hζ f₀ hcov₀ hf₀⟩
  -- the projectors sum to `1`
  have hsumA : ∑ i : {i // IsMinus (wtZ a) i}, minusProj (gen A) (wtZ a) i.1 = 1 := by
    rw [← Finset.sum_subtype (univ.filter (IsMinus (wtZ a))) (fun x => by simp)
      (fun i => minusProj (gen A) (wtZ a) i)]
    exact gen_minusProj_sum hA hAi hAw
  have hsumB : ∑ j : {j // IsPlus (wtZ b) j}, plusProj (gen B) (wtZ b) j.1 = 1 := by
    rw [← Finset.sum_subtype (univ.filter (IsPlus (wtZ b))) (fun x => by simp)
      (fun j => plusProj (gen B) (wtZ b) j)]
    exact gen_plusProj_sum hB hBi hBw
  have hN : ∀ F : Elem (unitaryPQ N p q) → Pair JA JB → N.C, ∑ i : {i // IsMinus (wtZ a) i},
      ∑ j : {j // IsPlus (wtZ b) j}, Nminus hp hq hG F (minusProj (gen A) (wtZ a) i.1)
        (plusProj (gen B) (wtZ b) j.1) = Nminus hp hq hG F 1 1 := by
    intro F
    rw [← hsumA, ← hsumB]
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm
  exact ⟨c, (hN f).symm.trans h1, (hN f₀).symm.trans h2⟩

include hp hq hgap hAi hAw hBi hBw hcov hcov₀ hsat hsat₀ in
/-- **The Casimir of two solutions.** For two smooth covariant functions `f`, `f₀` satisfying the equations, under
the gap condition with gap `2`: there is one complex number `κ` with `Ω f = κ f̂` and `Ω f₀ = κ f̂₀`. -/
theorem exists_Omega_eq : ∃ κ : ℂ, (∀ g, Omega hG f g = κ • hat f g) ∧ ∀ g, Omega hG f₀ g = κ • hat f₀ g := by
  obtain ⟨κ, hκ⟩ := Omega_eq_Nminus hp hq hG hc hR hA hB hAi hAw hBi hBw
  obtain ⟨c, h1, h2⟩ := exists_Nminus_one_one_eq hp hq hgap hA hB hAi hAw hBi hBw hG hc hR hf hf₀ hcov hcov₀ hsat
    hsat₀
  refine ⟨κ + 2 * c, fun g => ?_, fun g => ?_⟩
  · rw [hκ f hcov hf g, h1, Pi.smul_apply, add_smul, mul_smul]
  · rw [hκ f₀ hcov₀ hf₀ g, h2, Pi.smul_apply, add_smul, mul_smul]

/-- A function which is not identically `0`, in the form of the book (`ExistsForGap`), has a non-zero value. -/
theorem exists_ne_zero_of_ne {F : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (h : ¬ F = fun _ => TheoryLayer.Representations.zero N) : ∃ g₀ x₀, F g₀ x₀ ≠ 0 := by
  by_contra hne
  refine h (funext fun g => funext fun x => ?_)
  by_contra hx
  exact hne ⟨g, x, hx⟩

include hp hq hgap hAi hAw hBi hBw hcov hcov₀ hsat hsat₀ in
/-- **The Casimir eigenvalue of a solution is that of a reference solution.** Let `p, q ≥ 1`, let `A`, `B` be
irreducible representations of `U(p)`, `U(q)` with highest weights `a`, `b` satisfying the gap condition with gap
`2`, and let `f`, `f₀ : U(p,q) → A ⊗ B` be smooth covariant functions satisfying the equations of the book. Suppose
that `f₀` is not identically `0` and that for some families `D₁⁰ r s = R_{E_sr} f₀`, `D₂⁰ r s = R_{E_rs} D₁⁰ r s` of
complexified right derivatives `Σ_{r,s} D₂⁰ r s = c₀ f₀`. Then for all families `D₁ r s = R_{E_sr} f`,
`D₂ r s = R_{E_rs} D₁ r s` of complexified right derivatives `Σ_{r,s} D₂ r s = c₀ f`. -/
theorem casimir_of_reference (hne : ∃ g₀ x₀, f₀ g₀ x₀ ≠ 0) (c₀ : ℂ)
    (D₁₀ D₂₀ : Idx N p q → Idx N p q → Elem (unitaryPQ N p q) → Pair JA JB → N.C)
    (h₁₀ : ∀ r s, IsComplexRightDerivative hG f₀ (elementary s r) (D₁₀ r s))
    (h₂₀ : ∀ r s, IsComplexRightDerivative hG (D₁₀ r s) (elementary r s) (D₂₀ r s))
    (h₀ : ∀ g x, ∑ r, ∑ s, complexHom N (D₂₀ r s g x) = c₀ * complexHom N (f₀ g x)) :
    ∀ D₁ D₂ : Idx N p q → Idx N p q → Elem (unitaryPQ N p q) → Pair JA JB → N.C,
    (∀ r s, IsComplexRightDerivative hG f (elementary s r) (D₁ r s)) →
    (∀ r s, IsComplexRightDerivative hG (D₁ r s) (elementary r s) (D₂ r s)) →
    ∀ g x, ∑ r, ∑ s, complexHom N (D₂ r s g x) = c₀ * complexHom N (f g x) := by
  intro D₁ D₂ h₁ h₂ g x
  obtain ⟨κ, hκ, hκ₀⟩ := exists_Omega_eq hp hq hgap hA hB hAi hAw hBi hBw hG hc hR hf hf₀ hcov hcov₀ hsat hsat₀
  obtain ⟨g₀, x₀, hne⟩ := hne
  have hne' : complexHom N (f₀ g₀ x₀) ≠ 0 := fun h => hne (complexHom_injective N (h.trans (map_zero _).symm))
  have e₀ := h₀ g₀ x₀
  rw [sum_eq_Omega hG hc hR h₁₀ h₂₀, hκ₀, Pi.smul_apply, hat_apply, smul_eq_mul] at e₀
  have hc₀ : κ = c₀ := mul_right_cancel₀ hne' e₀
  rw [sum_eq_Omega hG hc hR h₁ h₂, hκ, Pi.smul_apply, hat_apply, smul_eq_mul, hc₀]

include hp hq hgap hAi hAw hBi hBw hcov hcov₀ hsat hsat₀ in
/-- **The Casimir eigenvalue of a solution is that of a reference solution**, with the assumption on the reference
solution `f₀` in the form of the conclusion: for all families of derivatives of `f₀`. -/
theorem casimir_of_reference' (hne : ∃ g₀ x₀, f₀ g₀ x₀ ≠ 0) (c₀ : ℂ)
    (h₀ : ∀ D₁ D₂ : Idx N p q → Idx N p q → Elem (unitaryPQ N p q) → Pair JA JB → N.C,
      (∀ r s, IsComplexRightDerivative hG f₀ (elementary s r) (D₁ r s)) →
      (∀ r s, IsComplexRightDerivative hG (D₁ r s) (elementary r s) (D₂ r s)) →
      ∀ g x, ∑ r, ∑ s, complexHom N (D₂ r s g x) = c₀ * complexHom N (f₀ g x)) :
    ∀ D₁ D₂ : Idx N p q → Idx N p q → Elem (unitaryPQ N p q) → Pair JA JB → N.C,
    (∀ r s, IsComplexRightDerivative hG f (elementary s r) (D₁ r s)) →
    (∀ r s, IsComplexRightDerivative hG (D₁ r s) (elementary r s) (D₂ r s)) →
    ∀ g x, ∑ r, ∑ s, complexHom N (D₂ r s g x) = c₀ * complexHom N (f g x) :=
  casimir_of_reference hp hq hgap hA hB hAi hAw hBi hBw hG hc hR hf hf₀ hcov hcov₀ hsat hsat₀ hne c₀
    (fun r s => rd hG (elementary s r) f₀) (fun r s => rd hG (elementary r s) (rd hG (elementary s r) f₀))
    (fun _ _ => rd_spec hG hR hf₀ _) (fun _ _ => rd_spec hG hR (isSmooth_rd hG hc hR hf₀ _) _)
    (h₀ _ _ (fun _ _ => rd_spec hG hR hf₀ _) fun _ _ => rd_spec hG hR (isSmooth_rd hG hc hR hf₀ _) _)

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
