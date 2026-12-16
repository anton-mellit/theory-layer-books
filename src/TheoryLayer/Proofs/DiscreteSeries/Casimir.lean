import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Kernel

/-!
# The Casimir eigenvalue of the solutions: statement and the rank-one normalisation

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Kernel`.

* **`CasimirLemma`** (a statement; proved as `casimirLemma` in `CasimirLemma.lean`): for the gap `2000 n³`, every
  smooth covariant function
  `f : U(p,q) → A ⊗ B` satisfying the equations of the book (square integrable or not) is an eigenfunction of the
  Casimir operator `Ω = Σ_{r,s} R_{E_rs} R_{E_sr}` (complexified right derivatives; `R_{E_rs}` applied last), with
  eigenvalue `HCParam.casimirValue l = |λ|² − |ρ|²` for the parameter `l = 2λ` of `(a | b)` (`lpar`). This is the
  normalisation of the compact edition: `GlModule.casimirK 1 = Σ_a Σ_b E_ab E_ba` and `HCParam.casimirValue`
  (`casimir_dsCoeffSmooth`: `Ω ψ_λ = casimirValue • ψ_λ`).
* **The rank-one computation** (`casimirK_rankOne`, `casimirValue_two`): in a `gl₂`-module, a vector `v` with
  `E₁₁ v = α v`, `E₂₂ v = β v` and `E₁₂ v = 0` has `Ω v = (α² + β² + α − β) v`; for a parameter `l` with `l₁ > l₂`,
  `casimirValue l = (l₁² + l₂² − 2)/4`. For `U(1,1)` with `τ(k) = k₁ᵃ k₂ᵇ` and `a > b`: the equation is `R₁₂ f = 0`,
  `R_{E₁₁} f = −a f`, `R_{E₂₂} f = −b f`, so `Ω f = (a² + b² − a + b) f`; and `l = (2a − 1, 2b + 1)` gives
  `casimirValue l = a² − a + b² + b`, the same number (`casimir_rankOne_eq_casimirValue`). This checks the sign
  conventions of `CasimirLemma`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Casimir

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Elem Pair)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ IsCovariant SatisfiesEquations HasGap)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsSmooth IsComplexRightDerivative)
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom)
open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix)
open TheoryLayer.Proofs.DiscreteSeries.Glue (sgn)
open TheoryLayer.Proofs.DiscreteSeries.Kernel (lpar)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.LinearAlgebra
open Finset

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

/-! ## The rank-one computation -/

section RankOne

variable {n : Type} [Fintype n] [DecidableEq n] {M : Type} [AddCommGroup M] [Module ℂ M]

/-- **The Casimir operator on a `gl₂`-module, for a vector killed by `E₁₂`.** -/
theorem casimirK_rankOne (ρ : GlModule n M) {i j : n} (hij : i ≠ j) (huniv : ∀ x, x = i ∨ x = j)
    {v : M} {α β : ℂ} (hi : ρ.E i i v = α • v) (hj : ρ.E j j v = β • v) (h0 : ρ.E i j v = 0) :
    ρ.casimirK 1 v = (α ^ 2 + β ^ 2 + α - β) • v := by
  have huniv' : (univ : Finset n) = {i, j} := by
    ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact huniv x
  have key : ρ.E i j (ρ.E j i v) - ρ.E j i (ρ.E i j v) = ρ.E i i v - ρ.E j j v := by
    have h := congrArg (fun T : Module.End ℂ M => T v)
      (ρ.map_bracket (Matrix.single i j 1) (Matrix.single j i 1))
    simp only [GlModule.E] at h ⊢
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, map_sub] at h
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    convert h.symm
  have hbr : ρ.E i j (ρ.E j i v) = ρ.E j i (ρ.E i j v) + (ρ.E i i v - ρ.E j j v) := by
    rw [← key]; abel
  have hfilt : ∀ x : n, (univ.filter fun y => (1 : n → ℤˣ) x = (1 : n → ℤˣ) y) = univ :=
    fun x => Finset.filter_true_of_mem fun y _ => rfl
  have hji : i ∉ ({j} : Finset n) := by simpa using hij
  simp only [GlModule.casimirK, GlModule.casimir, hfilt, huniv', Finset.sum_insert hji, Finset.sum_singleton,
    LinearMap.add_apply, Module.End.mul_apply]
  rw [hbr, h0, map_zero, zero_add, hi, hj, map_smul, map_smul, hi, hj]
  simp only [smul_smul, sq]
  module

/-- `casimirValue` for two indices with `l i > l j`. -/
theorem casimirValue_two {ε : n → ℤˣ} (l : HCParam ε) {i j : n} (hij : i ≠ j) (huniv : ∀ x, x = i ∨ x = j)
    (hl : l j < l i) : l.casimirValue = ((l i : ℝ) ^ 2 + (l j : ℝ) ^ 2 - 2) / 4 := by
  have huniv' : (univ : Finset n) = {i, j} := by
    ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact huniv x
  have hti : twoRho l ⊤ i = 1 := by
    simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and, huniv', filter_insert, filter_singleton,
      lt_irrefl, ite_false, hl, ite_true, not_lt.2 hl.le]
    simp
  have htj : twoRho l ⊤ j = -1 := by
    simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and, huniv', filter_insert, filter_singleton,
      lt_irrefl, ite_false, hl, ite_true, not_lt.2 hl.le]
    simp
  rw [HCParam.casimirValue, huniv', Finset.sum_insert (by simpa using hij), Finset.sum_singleton, hti, htj]
  push_cast
  ring

/-- **The rank-one check of the normalisation**: for `l = (2a − 1, 2b + 1)` (the parameter of `U(1,1)` with
`a > b`), the Casimir value `a² + b² − a + b` of `casimirK_rankOne` (with `α = −a`, `β = −b`) is
`HCParam.casimirValue l`. -/
theorem casimir_rankOne_eq_casimirValue {ε : n → ℤˣ} (l : HCParam ε) {i j : n} (hij : i ≠ j)
    (huniv : ∀ x, x = i ∨ x = j) (a b : ℤ) (hli : l i = 2 * a - 1) (hlj : l j = 2 * b + 1) (hab : b + 1 < a) :
    ((-a : ℂ) ^ 2 + (-b : ℂ) ^ 2 + (-a : ℂ) - (-b : ℂ)) = (l.casimirValue : ℂ) := by
  rw [casimirValue_two l hij huniv (by rw [hli, hlj]; omega), hli, hlj]
  push_cast
  ring

end RankOne

/-! ## The statement -/

/-- **The Casimir lemma** (the statement; the proof is `casimirLemma` in `CasimirLemma.lean`). For the gap `2000 n³`,
every smooth covariant `f : U(p,q) → A ⊗ B` which
satisfies the equations — square integrable or not — satisfies `Ω f = casimirValue(l) f` pointwise, where
`Ω f = Σ_{r,s} R_{E_rs} R_{E_sr} f` with the book's complexified right derivatives (`D₁ r s = R_{E_sr} f`,
`D₂ r s = R_{E_rs} D₁ r s`), and `l = 2λ` is the parameter of `(a | b)`, so `casimirValue l = |λ|² − |ρ|²`.
This is Hotta's form of Schmid's theorem: `Ω = |λ|² − |ρ|² − D*D` on the sections of the lowest `K`-type. -/
def CasimirLemma : Prop :=
  ∀ [TheoryLayer.DiscreteSeries.Claims1] (N : NumberSystem) (p q : N.Z)
    [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
    [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
    (JA JB : Type) [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
    (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C) (a : Weight N p) (b : Weight N q),
    IsDominant a → IsDominant b → HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b →
    ∀ (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B), IsIrreducible N A → HasHighestWeight A hA a →
    IsIrreducible N B → HasHighestWeight B hB b →
    ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q))
      (hR : IsRealForm (unitaryPQ N p q)) (f : Elem (unitaryPQ N p q) → Pair JA JB → N.C) (hf : IsSmooth hG f),
    IsCovariant A B f → SatisfiesEquations hG hc hR a b A B f hf →
    ∀ D₁ D₂ : Idx N p q → Idx N p q → Elem (unitaryPQ N p q) → Pair JA JB → N.C,
    (∀ r s, IsComplexRightDerivative hG f (elementary s r) (D₁ r s)) →
    (∀ r s, IsComplexRightDerivative hG (D₁ r s) (elementary r s) (D₂ r s)) →
    ∀ g x, ∑ r, ∑ s, complexHom N (D₂ r s g x) =
      ((lpar hp hq a b).casimirValue : ℂ) * complexHom N (f g x)

end TheoryLayer.Proofs.DiscreteSeries.Casimir
