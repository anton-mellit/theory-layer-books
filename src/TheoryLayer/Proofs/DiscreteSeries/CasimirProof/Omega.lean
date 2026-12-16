import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.SecondOrder

/-!
# The Casimir operator on covariant functions on `U(p,q)`

Untrusted proof code. Notation of `SecondOrder.lean`. For a function `F : U(p,q) → A ⊗ B`,
`Ω F = Σ_{r,s} (R_{E_rs} R_{E_sr} F)^` (`Omega`), the sum over all pairs of indices `r, s` in `{1, …, p + q}`; this
is the sum of the statement `CasimirLemma` (`sum_eq_Omega`: for any families `D₁ r s = R_{E_sr} F`,
`D₂ r s = R_{E_rs} D₁ r s` of complexified right derivatives, `Σ_{r,s} D₂ r s` is `Ω F`).

**Step 7** (`Omega_eq`). Let `A`, `B` be irreducible with highest weights `a`, `b`, and `F` smooth and covariant.
Split the sum over `r, s` by the blocks:

* `r = i`, `s = k` in the first block: by infinitesimal covariance `R_{E_ki} F` is the constant matrix
  `−(dA(E_ki) ⊗ 1)` applied to `F`, so `(R_{E_ik} R_{E_ki} F)^ = (dA(E_ki) dA(E_ik) ⊗ 1) F̂` (`hat_rd_rd_upper`), and
  `Σ_{i,k} dA(E_ki) dA(E_ik) = cas(a)` (`gen_casimir_eq`);
* `r`, `s` in the second block: `cas(b) F̂` in the same way (`hat_rd_rd_lower`);
* `r = i`, `s = j̄`: the sum is `Nplus 1 1 F` (`Nplus_one_one`); `r = j̄`, `s = i`: the sum is `Nminus 1 1 F`.

So `Ω F = (cas(a) + cas(b)) F̂ + Nplus 1 1 F + Nminus 1 1 F`. By Step 1, `Nminus 1 1 F = Nplus 1 1 F + ζ₁ F̂` with
a scalar `ζ₁` (`Z(1, 1) = tr 𝔸 ⊗ q − p ⊗ tr 𝔹`), hence (`Omega_eq_Nminus`) there is a complex number `κ`, depending
only on `A` and `B`, with `Ω F = κ F̂ + 2 Nminus 1 1 F` for every smooth covariant `F`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ IsCovariant)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsSmooth IsComplexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom)
open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Infinitesimal
open TheoryLayer.Proofs.DiscreteSeries.PieriBridge
open TheoryLayer.Proofs.DiscreteSeries.Pieri (cas)
open Matrix Polynomial

set_option linter.unusedSectionVars false

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (hG : IsMatrixGroup (unitaryPQ N p q))

/-- **The Casimir operator** `Ω F = Σ_{r,s} (R_{E_rs} R_{E_sr} F)^`. -/
def Omega (F : Elem (unitaryPQ N p q) → Pair JA JB → N.C) : Elem (unitaryPQ N p q) → Pair JA JB → ℂ :=
  fun g => ∑ r, ∑ s, hat (rd hG (elementary r s) (rd hG (elementary s r) F)) g

variable (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  {F : Elem (unitaryPQ N p q) → Pair JA JB → N.C}

include hc hR in
/-- The sum of the statement `CasimirLemma` is `Ω F`: for families `D₁ r s = R_{E_sr} F` and
`D₂ r s = R_{E_rs} D₁ r s` of complexified right derivatives, `Σ_{r,s} D₂ r s = Ω F`. -/
theorem sum_eq_Omega {D₁ D₂ : Idx N p q → Idx N p q → Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (h₁ : ∀ r s, IsComplexRightDerivative hG F (elementary s r) (D₁ r s))
    (h₂ : ∀ r s, IsComplexRightDerivative hG (D₁ r s) (elementary r s) (D₂ r s))
    (g : Elem (unitaryPQ N p q)) (x : Pair JA JB) :
    ∑ r, ∑ s, complexHom N (D₂ r s g x) = Omega hG F g x := by
  simp only [Omega, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [rd_eq hG hc hR (h₁ r s), rd_eq hG hc hR (h₂ r s)]
  rfl

/-- A double sum over `{1, …, p + q}`, split by the two blocks. -/
theorem sum_idx_idx {M : Type*} [AddCommMonoid M] (T : Idx N p q → Idx N p q → M) :
    ∑ r, ∑ s, T r s =
      (∑ i, ∑ k, T (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl k)) +
        ∑ i, ∑ l, T (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inr l))) +
      (∑ j, ∑ k, T (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inl k)) +
        ∑ j, ∑ l, T (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l))) := by
  have h : ∀ f : Idx N p q → M,
      ∑ r, f r = ∑ i, f (emb hp hq (Sum.inl i)) + ∑ j, f (emb hp hq (Sum.inr j)) := fun f => by
    rw [← (emb hp hq).sum_comp, Fintype.sum_sum_type]
  rw [h]
  simp only [fun r => h (T r), Finset.sum_add_distrib]

/-- `Nplus 1 1 F = Σ_{i,j} (R_{E_{i j̄}} R_{E_{j̄ i}} F)^`. -/
theorem Nplus_one_one (g : Elem (unitaryPQ N p q)) :
    Nplus hp hq hG F 1 1 g = ∑ i, ∑ j, hat (rd hG (eUp hp hq i j) (rd hG (eDown hp hq j i) F)) g := by
  rw [Nplus_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, ten_one, Matrix.one_mulVec]
  · intro j' _ hj'
    rw [Matrix.one_apply_ne (Ne.symm hj'), map_zero, Matrix.zero_mulVec]
  · intro h
    exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hi'), map_zero, LinearMap.zero_apply, Matrix.zero_mulVec]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `Nminus 1 1 F = Σ_{i,j} (R_{E_{j̄ i}} R_{E_{i j̄}} F)^`. -/
theorem Nminus_one_one (g : Elem (unitaryPQ N p q)) :
    Nminus hp hq hG F 1 1 g = ∑ i, ∑ j, hat (rd hG (eDown hp hq j i) (rd hG (eUp hp hq i j) F)) g := by
  rw [Nminus_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, ten_one, Matrix.one_mulVec]
  · intro j' _ hj'
    rw [Matrix.one_apply_ne (Ne.symm hj'), map_zero, Matrix.zero_mulVec]
  · intro h
    exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hi'), map_zero, LinearMap.zero_apply, Matrix.zero_mulVec]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable {A : Un N p → JA → JA → N.C} {B : Un N q → JB → JB → N.C} (hA : IsRepresentationOfUn A)
  (hB : IsRepresentationOfUn B)

include hc hR hA hB in
/-- **Two derivatives in the first block**: `(R_{E_ik} R_{E_ki} F)^ = (dA(E_ki) dA(E_ik) ⊗ 1) F̂` for a smooth
covariant `F`. -/
theorem hat_rd_rd_upper (hcov : IsCovariant A B F) (hF : IsSmooth hG F) (i k : Index N p)
    (g : Elem (unitaryPQ N p q)) :
    hat (rd hG (elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl k)))
      (rd hG (elementary (emb hp hq (Sum.inl k)) (emb hp hq (Sum.inl i))) F)) g =
      ten (gen A k i * gen A i k) (1 : Module.End ℂ (JB → ℂ)) *ᵥ hat F g := by
  have h1 : ∀ g', hat (rd hG (elementary (emb hp hq (Sum.inl k)) (emb hp hq (Sum.inl i))) F) g' =
      (-ten (gen A k i) (1 : Module.End ℂ (JB → ℂ))) *ᵥ hat F g' := by
    intro g'
    rw [Matrix.neg_mulVec, ten_gen_left]
    exact complexRightDerivative_elementary_upper hp hq A B hA hB hG hcov k i _ _ rfl rfl (rd_spec hG hR hF _) g'
  have h2 := rd_const hG hc hR hF (isSmooth_rd hG hc hR hF _)
    (elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl k))) _ h1 g
  have h3 : hat (rd hG (elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl k))) F) g =
      -(ten (gen A i k) (1 : Module.End ℂ (JB → ℂ)) *ᵥ hat F g) := by
    rw [ten_gen_left]
    exact complexRightDerivative_elementary_upper hp hq A B hA hB hG hcov i k _ _ rfl rfl (rd_spec hG hR hF _) g
  rw [h2, h3, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, ten_mulVec_ten_mulVec, mul_one]

include hc hR hA hB in
/-- **Two derivatives in the second block**: `(R_{E_{j̄ l̄}} R_{E_{l̄ j̄}} F)^ = (1 ⊗ dB(E_lj) dB(E_jl)) F̂` for a
smooth covariant `F`. -/
theorem hat_rd_rd_lower (hcov : IsCovariant A B F) (hF : IsSmooth hG F) (j l : Index N q)
    (g : Elem (unitaryPQ N p q)) :
    hat (rd hG (elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l)))
      (rd hG (elementary (emb hp hq (Sum.inr l)) (emb hp hq (Sum.inr j))) F)) g =
      ten (1 : Module.End ℂ (JA → ℂ)) (gen B l j * gen B j l) *ᵥ hat F g := by
  have h1 : ∀ g', hat (rd hG (elementary (emb hp hq (Sum.inr l)) (emb hp hq (Sum.inr j))) F) g' =
      (-ten (1 : Module.End ℂ (JA → ℂ)) (gen B l j)) *ᵥ hat F g' := by
    intro g'
    rw [Matrix.neg_mulVec, ten_gen_right]
    exact complexRightDerivative_elementary_lower hp hq A B hA hB hG hcov l j _ _ rfl rfl (rd_spec hG hR hF _) g'
  have h2 := rd_const hG hc hR hF (isSmooth_rd hG hc hR hF _)
    (elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l))) _ h1 g
  have h3 : hat (rd hG (elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l))) F) g =
      -(ten (1 : Module.End ℂ (JA → ℂ)) (gen B j l) *ᵥ hat F g) := by
    rw [ten_gen_right]
    exact complexRightDerivative_elementary_lower hp hq A B hA hB hG hcov j l _ _ rfl rfl (rd_spec hG hR hF _) g
  rw [h2, h3, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, ten_mulVec_ten_mulVec, mul_one]

variable (hAi : IsIrreducible N A) {a : Weight N p} (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B)
  {b : Weight N q} (hBw : HasHighestWeight B hB b)

include hc hR hAi hAw hBi hBw in
/-- **Step 7.** For a smooth covariant `F`: `Ω F = (cas(a) + cas(b)) F̂ + Nplus 1 1 F + Nminus 1 1 F`. -/
theorem Omega_eq (hcov : IsCovariant A B F) (hF : IsSmooth hG F) (g : Elem (unitaryPQ N p q)) :
    Omega hG F g = (cas (fun k => (wtZ a k : ℂ)) + cas (fun k => (wtZ b k : ℂ))) • hat F g +
      Nplus hp hq hG F 1 1 g + Nminus hp hq hG F 1 1 g := by
  have hcasA : ∑ i, ∑ k, gen A k i * gen A i k = cas (fun k => (wtZ a k : ℂ)) • 1 := by
    rw [Finset.sum_comm]
    exact gen_casimir_eq hA hAi hAw
  have hcasB : ∑ j, ∑ l, gen B l j * gen B j l = cas (fun k => (wtZ b k : ℂ)) • 1 := by
    rw [Finset.sum_comm]
    exact gen_casimir_eq hB hBi hBw
  have e11 : ∑ i, ∑ k, hat (rd hG (elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl k)))
      (rd hG (elementary (emb hp hq (Sum.inl k)) (emb hp hq (Sum.inl i))) F)) g =
      cas (fun k => (wtZ a k : ℂ)) • hat F g := by
    simp only [hat_rd_rd_upper hp hq hG hc hR hA hB hcov hF]
    have e : ten (∑ i, ∑ k, gen A k i * gen A i k) (1 : Module.End ℂ (JB → ℂ)) *ᵥ hat F g =
        ∑ i, ∑ k, ten (gen A k i * gen A i k) (1 : Module.End ℂ (JB → ℂ)) *ᵥ hat F g := by
      simp only [map_sum, LinearMap.sum_apply, Matrix.sum_mulVec]
    rw [← e, hcasA, map_smul, LinearMap.smul_apply, ten_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e22 : ∑ j, ∑ l, hat (rd hG (elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l)))
      (rd hG (elementary (emb hp hq (Sum.inr l)) (emb hp hq (Sum.inr j))) F)) g =
      cas (fun k => (wtZ b k : ℂ)) • hat F g := by
    simp only [hat_rd_rd_lower hp hq hG hc hR hA hB hcov hF]
    have e : ten (1 : Module.End ℂ (JA → ℂ)) (∑ j, ∑ l, gen B l j * gen B j l) *ᵥ hat F g =
        ∑ j, ∑ l, ten (1 : Module.End ℂ (JA → ℂ)) (gen B l j * gen B j l) *ᵥ hat F g := by
      simp only [map_sum, Matrix.sum_mulVec]
    rw [← e, hcasB, map_smul, ten_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e12 := Nplus_one_one hp hq hG (F := F) g
  have e21 := Nminus_one_one hp hq hG (F := F) g
  rw [Finset.sum_comm] at e21
  rw [Omega, sum_idx_idx hp hq, e11, e22]
  rw [e12, e21, add_smul]
  simp only [eUp, eDown]
  abel

include hc hR hAi hAw hBi hBw in
/-- **The Casimir in terms of `Nminus 1 1`**: there is a complex number `κ`, depending only on `A` and `B`, such
that `Ω F = κ F̂ + 2 Nminus 1 1 F` for every smooth covariant `F`. -/
theorem Omega_eq_Nminus : ∃ κ : ℂ, ∀ F : Elem (unitaryPQ N p q) → Pair JA JB → N.C, IsCovariant A B F →
    IsSmooth hG F → ∀ g, Omega hG F g = κ • hat F g + (2 : ℂ) • Nminus hp hq hG F 1 1 g := by
  obtain ⟨ζ, hζ⟩ := Zop_scalar hA hB hAi hAw hBi hBw 1 1
  rw [map_one, map_one] at hζ
  refine ⟨cas (fun k => (wtZ a k : ℂ)) + cas (fun k => (wtZ b k : ℂ)) - ζ, fun F hcov hF g => ?_⟩
  have h1 := Nminus_eq_Nplus_transpose hp hq hG 1 1 hc hR hA hB hcov hF g
  rw [Matrix.transpose_one, Matrix.transpose_one, hζ, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  rw [Omega_eq hp hq hG hc hR hA hB hAi hAw hBi hBw hcov hF g, h1]
  module

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
