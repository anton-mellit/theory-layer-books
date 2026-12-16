import Mathlib
import TheoryLayer.Books.Series
import TheoryLayer.Proofs.LinearAlgebra
import TheoryLayer.Proofs.Arithmetic

/-!
# Bridges for the book `TheoryLayer.Books.Series`

Untrusted proof code. The book has no claims; this file translates its notions into Mathlib's, along
`intEquiv N.Z : N.Z ≃+*o ℤ` and `realEquiv N.R : N.R ≃+*o ℝ`.

**Bridges**:

* `realEquiv_sum_interval`: the book's sum over the interval `{m, …, n}` is the sum over `k < n + 1 − m` of the
  terms at `m + k`;
* `hasAbsoluteSum_iff`: `HasAbsoluteSum N m a L` if and only if the series `∑ₖ a(m + k)`, transported to `ℝ`, is
  absolutely summable (`Summable` of the absolute values) with sum `L` (`HasSum`);
* `isDirichletTerms_iff`: `IsDirichletTerms N s t` if and only if `t n = n ^ (-s)` (Mathlib's `Real.rpow`) for all
  `n ≥ 1`.
-/

namespace TheoryLayer.Proofs.Series

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Elem Interval)
open TheoryLayer.Series (HasAbsoluteSum IsDirichletTerms)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.Arithmetic (intEquiv_injective intEquiv_le_iff intEquiv_lt_iff intEquiv_pos_iff
  intEquiv_intEquiv_symm realEquiv_cast)
open TheoryLayer.Proofs.ExpLog (exp_eq realEquiv_injective)
open Filter Topology

section

variable {N : NumberSystem}

/-! ## Sums over intervals -/

/-- The interval `{m, …, n}` is in bijection with `{0, …, n − m}` (empty if `n < m`) by `i ↦ i − m`. -/
noncomputable def intervalEquivRange (m n : N.Z) :
    Elem (Interval N m n) ≃ Finset.range (intEquiv N.Z n + 1 - intEquiv N.Z m).toNat where
  toFun e := ⟨(intEquiv N.Z e.val - intEquiv N.Z m).toNat, by
    have h1 := (intEquiv_le_iff m e.val).1 e.mem.1
    have h2 := (intEquiv_le_iff e.val n).1 e.mem.2
    rw [Finset.mem_range]
    omega⟩
  invFun k := ⟨m + (k.val : N.Z), by
    have hk := Finset.mem_range.1 k.2
    refine ⟨?_, ?_⟩
    · show m ≤ m + (k.val : N.Z)
      rw [intEquiv_le_iff, map_add, map_natCast]
      omega
    · show m + (k.val : N.Z) ≤ n
      rw [intEquiv_le_iff, map_add, map_natCast]
      omega⟩
  left_inv e := Elem.ext' (by
    have h1 := (intEquiv_le_iff m e.val).1 e.mem.1
    show m + (((intEquiv N.Z e.val - intEquiv N.Z m).toNat : ℕ) : N.Z) = e.val
    apply intEquiv_injective
    rw [map_add, map_natCast]
    omega)
  right_inv k := Subtype.ext (by
    show (intEquiv N.Z (m + (k.val : N.Z)) - intEquiv N.Z m).toNat = k.val
    rw [map_add, map_natCast]
    omega)

/-- **Bridge: the book's sum over an interval** `{m, …, n}` is the sum of the terms at `m + k`, `k < n + 1 − m`. -/
theorem realEquiv_sum_interval [TheoryLayer.Arithmetic.Claims1] (m n : N.Z) (g : N.Z → N.R) :
    realEquiv N.R (TheoryLayer.Fields.sum fun k : Elem (Interval N m n) => g k.val) =
      ∑ k ∈ Finset.range (intEquiv N.Z n + 1 - intEquiv N.Z m).toNat, realEquiv N.R (g (m + k)) := by
  have := finite_of_finite (Elem (Interval N m n))
  let _ := Fintype.ofFinite (Elem (Interval N m n))
  rw [sum_eq_sum, map_sum, ← Finset.sum_coe_sort (Finset.range _)]
  refine Fintype.sum_equiv (intervalEquivRange m n) _ _ fun e => ?_
  show realEquiv N.R (g e.val) = realEquiv N.R (g (m + (((intEquiv N.Z e.val - intEquiv N.Z m).toNat : ℕ) : N.Z)))
  congr 2
  have h1 := (intEquiv_le_iff m e.val).1 e.mem.1
  apply intEquiv_injective
  rw [map_add, map_natCast]
  omega

/-- The partial sums for `n = m + K − 1`, `K ≥ 0`. -/
theorem realEquiv_sum_interval_nat [TheoryLayer.Arithmetic.Claims1] (m : N.Z) (K : ℕ) (g : N.Z → N.R) :
    realEquiv N.R (TheoryLayer.Fields.sum fun k : Elem (Interval N m (m + (K : N.Z) - 1)) => g k.val) =
      ∑ k ∈ Finset.range K, realEquiv N.R (g (m + k)) := by
  rw [realEquiv_sum_interval]
  congr 2
  rw [map_sub, map_add, map_natCast, map_one]
  omega

/-! ## Absolutely convergent series -/

/-- A non-negative real number whose square is `y²` is `|y|`. -/
theorem eq_abs_of_mul_self {x y : ℝ} (hx : 0 ≤ x) (h : x * x = y * y) : x = |y| :=
  (mul_self_inj hx (abs_nonneg y)).1 (by rw [abs_mul_abs_self]; exact h)

/-- **Bridge: absolutely convergent series.** `a(m) + a(m + 1) + …` converges absolutely with sum `L` in the book's
sense if and only if, transported to `ℝ`, the series `∑ₖ a(m + k)` is absolutely summable with sum `L`. -/
theorem hasAbsoluteSum_iff [TheoryLayer.Arithmetic.Claims1] (m : N.Z) (a : N.Z → N.R) (L : N.R) :
    HasAbsoluteSum N m a L ↔
      Summable (fun k : ℕ => |realEquiv N.R (a (m + k))|) ∧
        HasSum (fun k : ℕ => realEquiv N.R (a (m + k))) (realEquiv N.R L) := by
  set f : ℕ → ℝ := fun k => realEquiv N.R (a (m + k)) with hf
  have hpartial : ∀ K : ℕ,
      realEquiv N.R (TheoryLayer.Fields.sum fun k : Elem (Interval N m (m + (K : N.Z) - 1)) => a k.val) =
        ∑ k ∈ Finset.range K, f k := fun K => realEquiv_sum_interval_nat m K a
  constructor
  · rintro ⟨hconv, r, B, hr, hB⟩
    have hconv : ∀ ε : N.R, 0 < ε → ∃ n₀ : N.Z, ∀ n : N.Z, n₀ ≤ n →
        (TheoryLayer.Fields.sum (fun k : Elem (Interval N m n) => a k.val) - L) *
          (TheoryLayer.Fields.sum (fun k : Elem (Interval N m n) => a k.val) - L) < ε := hconv
    have hB : ∀ n : N.Z, TheoryLayer.Fields.sum (fun k : Elem (Interval N m n) => r k.val) ≤ B := hB
    -- the absolute values
    have hr' : ∀ k, realEquiv N.R (r k) = |realEquiv N.R (a k)| := fun k => by
      have h1 : (0 : N.R) ≤ r k := (hr k).1
      have h2 : r k * r k = a k * a k := (hr k).2
      apply eq_abs_of_mul_self
      · rw [← map_zero (realEquiv N.R)]; exact (OrderIsoClass.map_le_map_iff (realEquiv N.R)).2 h1
      · rw [← map_mul, ← map_mul, h2]
    have hsumm : Summable fun k : ℕ => |f k| := by
      refine summable_of_sum_range_le (c := realEquiv N.R B) (fun k => abs_nonneg _) fun K => ?_
      have h1 := (OrderIsoClass.map_le_map_iff (realEquiv N.R)).2 (hB (m + (K : N.Z) - 1))
      rw [realEquiv_sum_interval_nat] at h1
      simpa only [hr'] using h1
    refine ⟨hsumm, ?_⟩
    have hs : HasSum f (∑' k, f k) := (hsumm.of_abs).hasSum
    have hlim : Tendsto (fun K => ∑ k ∈ Finset.range K, f k) atTop (𝓝 (realEquiv N.R L)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := hconv ((realEquiv N.R).symm (ε * ε)) (by
        show (0 : N.R) < (realEquiv N.R).symm (ε * ε)
        rw [← map_lt_map_iff (realEquiv N.R), map_zero, OrderRingIso.apply_symm_apply]; positivity)
      refine ⟨(intEquiv N.Z n₀ - intEquiv N.Z m + 1).toNat, fun K hK => ?_⟩
      have hle : n₀ ≤ m + (K : N.Z) - 1 := by
        rw [intEquiv_le_iff, map_sub, map_add, map_natCast, map_one]; omega
      have h1 := (map_lt_map_iff (realEquiv N.R)).2 (hn₀ (m + (K : N.Z) - 1) hle)
      rw [OrderRingIso.apply_symm_apply] at h1
      have h2 : (∑ k ∈ Finset.range K, f k - realEquiv N.R L) * (∑ k ∈ Finset.range K, f k - realEquiv N.R L) <
          ε * ε := by
        have h3 : realEquiv N.R ((TheoryLayer.Fields.sum fun k : Elem (Interval N m (m + (K : N.Z) - 1)) =>
            a k.val) - L) = ∑ k ∈ Finset.range K, f k - realEquiv N.R L := by
          rw [map_sub, hpartial]
        rw [← h3, ← map_mul]
        exact h1
      rw [Real.dist_eq]
      exact abs_lt_of_sq_lt_sq (by simpa only [sq] using h2) hε.le
    have := tendsto_nhds_unique hlim hs.tendsto_sum_nat
    rwa [this]
  · rintro ⟨hsumm, hs⟩
    refine ⟨fun ε hε => ?_, ?_⟩
    · have hε' : 0 < realEquiv N.R ε := by
        rw [← map_zero (realEquiv N.R)]; exact (map_lt_map_iff (realEquiv N.R)).2 hε
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hs.tendsto_sum_nat (Real.sqrt (realEquiv N.R ε))
        (Real.sqrt_pos.2 hε')
      refine ⟨m + (K₀ : N.Z), fun n hn => ?_⟩
      have hn' : m + (K₀ : N.Z) ≤ n := hn
      show (TheoryLayer.Fields.sum (fun k : Elem (Interval N m n) => a k.val) - L) *
          (TheoryLayer.Fields.sum (fun k : Elem (Interval N m n) => a k.val) - L) < ε
      rw [← map_lt_map_iff (realEquiv N.R), map_mul, map_sub, realEquiv_sum_interval]
      have hK : K₀ ≤ (intEquiv N.Z n + 1 - intEquiv N.Z m).toNat := by
        have := (intEquiv_le_iff _ _).1 hn'
        rw [map_add, map_natCast] at this
        omega
      have h1 := hK₀ _ hK
      rw [Real.dist_eq] at h1
      have h2 := abs_nonneg (∑ k ∈ Finset.range (intEquiv N.Z n + 1 - intEquiv N.Z m).toNat,
        realEquiv N.R (a (m + k)) - realEquiv N.R L)
      have h3 := Real.sq_sqrt hε'.le
      nlinarith [abs_mul_abs_self (∑ k ∈ Finset.range (intEquiv N.Z n + 1 - intEquiv N.Z m).toNat,
        realEquiv N.R (a (m + k)) - realEquiv N.R L)]
    · refine ⟨fun k => (realEquiv N.R).symm |realEquiv N.R (a k)|,
        (realEquiv N.R).symm (∑' k, |f k|), fun k => ⟨?_, ?_⟩, fun n => ?_⟩
      · show (0 : N.R) ≤ (realEquiv N.R).symm |realEquiv N.R (a k)|
        rw [← OrderIsoClass.map_le_map_iff (realEquiv N.R), map_zero, OrderRingIso.apply_symm_apply]
        exact abs_nonneg _
      · show (realEquiv N.R).symm |realEquiv N.R (a k)| * (realEquiv N.R).symm |realEquiv N.R (a k)| = a k * a k
        apply realEquiv_injective N
        rw [map_mul, map_mul, OrderRingIso.apply_symm_apply, abs_mul_abs_self]
      · show TheoryLayer.Fields.sum (fun k : Elem (Interval N m n) =>
            (realEquiv N.R).symm |realEquiv N.R (a k.val)|) ≤ (realEquiv N.R).symm (∑' k, |f k|)
        rw [← OrderIsoClass.map_le_map_iff (realEquiv N.R),
          realEquiv_sum_interval m n fun x => (realEquiv N.R).symm |realEquiv N.R (a x)|,
          OrderRingIso.apply_symm_apply]
        simp only [OrderRingIso.apply_symm_apply]
        exact hsumm.sum_le_tsum _ fun k _ => abs_nonneg _

end

/-! ## Dirichlet terms -/

section Dirichlet

variable [TheoryLayer.ExpLog.Claims1] {N : NumberSystem}

/-- **Bridge: Dirichlet terms.** `t(n) = n⁻ˢ` in the book's sense if and only if `t n = n ^ (-s)` (Mathlib's
`Real.rpow`), transported, for every `n ≥ 1`. -/
theorem isDirichletTerms_iff (s : N.R) (t : N.Z → N.R) :
    IsDirichletTerms N s t ↔
      ∀ n : N.Z, 0 < n → realEquiv N.R (t n) = (intEquiv N.Z n : ℝ) ^ (-realEquiv N.R s) := by
  constructor
  · intro h n hn
    have hn' : (0 : ℝ) < intEquiv N.Z n := by exact_mod_cast (intEquiv_pos_iff n).1 hn
    have h1 := h n ((realEquiv N.R).symm (Real.log (intEquiv N.Z n))) hn (by
      apply realEquiv_injective N
      rw [exp_eq, OrderRingIso.apply_symm_apply, Real.exp_log hn', realEquiv_cast])
    have h2 := congrArg (realEquiv N.R) h1
    rw [show realEquiv N.R (Arithmetic.one : N.R) = 1 from map_one _] at h2
    have h3 : realEquiv N.R (t n) * Real.exp (realEquiv N.R s * Real.log (intEquiv N.Z n)) = 1 := by
      rw [← h2]
      show _ = realEquiv N.R (t n * TheoryLayer.ExpLog.exp N (s * (realEquiv N.R).symm (Real.log (intEquiv N.Z n))))
      rw [map_mul, exp_eq, map_mul, OrderRingIso.apply_symm_apply]
    rw [Real.rpow_def_of_pos hn', mul_neg, Real.exp_neg, mul_comm (Real.log _)]
    exact eq_inv_of_mul_eq_one_left h3
  · intro h n y hn hy
    have hn' : (0 : ℝ) < intEquiv N.Z n := by exact_mod_cast (intEquiv_pos_iff n).1 hn
    have hy' : realEquiv N.R y = Real.log (intEquiv N.Z n) := by
      have h1 := congrArg (realEquiv N.R) hy
      rw [exp_eq, realEquiv_cast] at h1
      rw [← h1, Real.log_exp]
    show t n * TheoryLayer.ExpLog.exp N (s * y) = 1
    apply realEquiv_injective N
    rw [map_mul, exp_eq, map_mul, h n hn, hy', map_one, Real.rpow_def_of_pos hn', mul_neg, Real.exp_neg,
      mul_comm (Real.log _)]
    exact inv_mul_cancel₀ (Real.exp_pos _).ne'

end Dirichlet

end TheoryLayer.Proofs.Series
