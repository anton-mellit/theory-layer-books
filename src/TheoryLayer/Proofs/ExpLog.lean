import Mathlib
import TheoryLayer.Books.ExpLog
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.Numbers

/-!
# Proofs for the book `TheoryLayer.Books.ExpLog`

Untrusted proof code. Everything is transported to Mathlib along the isomorphism `realEquiv N.R : N.R ≃+*o ℝ`.

* `real_exp_unique`: a function `f : ℝ → ℝ` with `f (x + y) = f x * f y` and `1 + x ≤ f x` is `Real.exp`
  (`f 0 = 1`, `f x f (-x) = 1`, so `1 + x ≤ f x ≤ 1 / (1 - x)` near `0`; hence `f' (0) = 1`, `f' = f`, and
  `f · exp (-x)` is constant).
* `isExp_iff`: `E` is an exponential function of the book if and only if it is `Real.exp` transported.

**Bridges** (for every instance of the claims, so that they apply wherever the book's functions occur):

* `exp_eq`: `realEquiv N.R (exp N x) = Real.exp (realEquiv N.R x)`;
* `log_eq`: `realEquiv N.R (log N x hx) = Real.log (realEquiv N.R x)`;
* `rpow_eq`: `realEquiv N.R (rpow N x hx a) = realEquiv N.R x ^ realEquiv N.R a` (Mathlib's `Real.rpow`).

The claims of the book follow.
-/

namespace TheoryLayer.Proofs.ExpLog

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Logic (the)
open TheoryLayer.Proofs.Logic (the_spec eq_the)
open TheoryLayer.ExpLog (IsExp)
open TheoryLayer.Proofs.Numbers
open Filter Asymptotics

/-! ## The exponential function of `ℝ` is characterised by the book's two properties -/

/-- **Characterisation of `Real.exp`.** A function `f : ℝ → ℝ` with `f (x + y) = f x * f y` and `1 + x ≤ f x` for
all `x` and `y` is `Real.exp`. -/
theorem real_exp_unique (f : ℝ → ℝ) (hadd : ∀ x y, f (x + y) = f x * f y) (hge : ∀ x, 1 + x ≤ f x) :
    f = Real.exp := by
  have h0 : f 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have hpos : 0 < f 0 := by linarith [hge 0]
    have h' : f 0 * (f 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · linarith
    · linarith
  have hneg : ∀ x, f x * f (-x) = 1 := fun x => by rw [← hadd, add_neg_cancel, h0]
  have hpos : ∀ x, 0 < f x := fun x => by
    have h1 : f x = f (x / 2) * f (x / 2) := by rw [← hadd]; ring_nf
    have h2 : f x ≠ 0 := fun h => by
      have := hneg x
      rw [h, zero_mul] at this
      exact zero_ne_one this
    exact lt_of_le_of_ne (h1 ▸ mul_self_nonneg _) (Ne.symm h2)
  have hup : ∀ x, x < 1 → f x * (1 - x) ≤ 1 := fun x _ => by
    have h1 := hge (-x)
    have h2 := hneg x
    have h3 := hpos x
    nlinarith
  have hd0 : HasDerivAt f 1 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hO : (fun h => f (0 + h) - f 0 - h • (1 : ℝ)) =O[nhds 0] fun h => h ^ 2 := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
        with h hh
      obtain ⟨hh1, hh2⟩ := hh
      have hlow : 0 ≤ f h - 1 - h := by linarith [hge h]
      rw [zero_add, h0, smul_eq_mul, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlow,
        abs_of_nonneg (sq_nonneg h)]
      have h1 := hup h (by linarith)
      nlinarith [mul_nonneg hlow (show (0 : ℝ) ≤ 1 / 2 - h by linarith)]
    exact hO.trans_isLittleO (isLittleO_pow_id one_lt_two)
  have hd : ∀ x, HasDerivAt f (f x) x := fun x => by
    have h2 : HasDerivAt (fun y => f (y - x)) 1 x := HasDerivAt.comp_sub_const x x (by rwa [sub_self])
    have h3 : HasDerivAt (fun y => f x * f (y - x)) (f x * 1) x := h2.const_mul (f x)
    have h4 : (fun y => f x * f (y - x)) = f := funext fun y => by rw [← hadd]; ring_nf
    rwa [mul_one, h4] at h3
  have hg : ∀ y, HasDerivAt (fun y => f y * Real.exp (-y)) 0 y := fun y => by
    have := (hd y).mul (hasDerivAt_neg y).exp
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv)
  funext x
  have h1 : f x * Real.exp (-x) = 1 := by
    have := hconst x 0
    rwa [neg_zero, Real.exp_zero, mul_one, h0] at this
  calc f x = f x * Real.exp (-x) * Real.exp x := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one]
    _ = Real.exp x := by rw [h1, one_mul]

/-- `Real.exp` has the book's two properties. -/
theorem real_exp_add_le : (∀ x y, Real.exp (x + y) = Real.exp x * Real.exp y) ∧ ∀ x, 1 + x ≤ Real.exp x :=
  ⟨Real.exp_add, fun x => by rw [add_comm]; exact Real.add_one_le_exp x⟩

/-! ## Transport to `ℝ` -/

section Transport

variable (N : NumberSystem)

/-- **The book's exponential functions are `Real.exp`**, transported along `realEquiv N.R`. -/
theorem isExp_iff (E : N.R → N.R) :
    IsExp N E ↔ ∀ x, realEquiv N.R (E x) = Real.exp (realEquiv N.R x) := by
  set φ := realEquiv N.R
  constructor
  · rintro ⟨hadd, hge⟩
    have hadd' : ∀ x y : N.R, E (x + y) = E x * E y := hadd
    have hge' : ∀ x : N.R, 1 + x ≤ E x := hge
    have h := real_exp_unique (fun t => φ (E (φ.symm t)))
      (fun s t => by
        show φ (E (φ.symm (s + t))) = φ (E (φ.symm s)) * φ (E (φ.symm t))
        rw [map_add, hadd', map_mul])
      (fun t => by
        have h1 := (map_le_map_iff φ).2 (hge' (φ.symm t))
        rwa [map_add, map_one, OrderRingIso.apply_symm_apply] at h1)
    intro x
    have h2 := congrFun h (φ x)
    simpa only [OrderRingIso.symm_apply_apply] using h2
  · intro h
    have hE : ∀ x, E x = φ.symm (Real.exp (φ x)) := fun x => by rw [← h x, OrderRingIso.symm_apply_apply]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · show E (x + y) = E x * E y
      rw [hE, hE, hE, map_add, Real.exp_add, map_mul]
    · show 1 + x ≤ E x
      rw [← map_le_map_iff φ, h, map_add, map_one]
      exact real_exp_add_le.2 _

/-- `realEquiv N.R` is injective (stated for its coercion to a function). -/
theorem realEquiv_injective : Function.Injective (realEquiv N.R) := EquivLike.injective _

/-- The book's exponential function of `N`: `Real.exp`, transported along `realEquiv N.R`. -/
noncomputable def realExp (x : N.R) : N.R := (realEquiv N.R).symm (Real.exp (realEquiv N.R x))

theorem isExp_realExp : IsExp N (realExp N) :=
  (isExp_iff N _).2 fun _ => OrderRingIso.apply_symm_apply _ _

theorem expExistsUnique : TheoryLayer.ExpLog.ExpExistsUnique := fun N =>
  ⟨realExp N, isExp_realExp N, fun E hE => funext fun x =>
    realEquiv_injective N (by rw [(isExp_iff N E).1 hE x]; exact (OrderRingIso.apply_symm_apply _ _).symm)⟩

/-- The first claims of the book `TheoryLayer.Books.ExpLog`. -/
theorem claims1 : TheoryLayer.ExpLog.Claims1 := ⟨expExistsUnique⟩

/-! ## Bridges -/

/-- **Bridge: the book's `exp` is `Real.exp`**, transported along `realEquiv N.R`. -/
theorem exp_eq [TheoryLayer.ExpLog.Claims1] (x : N.R) :
    realEquiv N.R (TheoryLayer.ExpLog.exp N x) = Real.exp (realEquiv N.R x) :=
  (isExp_iff N _).1 (the_spec _) x

/-- The book's `exp` is `Real.exp`, transported along `realEquiv N.R`. -/
theorem exp_eq' [TheoryLayer.ExpLog.Claims1] (x : N.R) :
    TheoryLayer.ExpLog.exp N x = (realEquiv N.R).symm (Real.exp (realEquiv N.R x)) := by
  rw [← exp_eq, OrderRingIso.symm_apply_apply]

/-- The book's `exp` is injective. -/
theorem exp_injective [TheoryLayer.ExpLog.Claims1] : Function.Injective (TheoryLayer.ExpLog.exp N) := fun x y h => by
  have h' := congrArg (realEquiv N.R) h
  rw [exp_eq, exp_eq] at h'
  exact realEquiv_injective N (Real.exp_injective h')

/-- `0 < x` in the book's real numbers if and only if `0 < realEquiv N.R x`. -/
theorem pos_iff (x : N.R) : 0 < x ↔ 0 < realEquiv N.R x := by
  rw [← map_zero (realEquiv N.R), map_lt_map_iff]

theorem logExistsUnique [TheoryLayer.ExpLog.Claims1] : TheoryLayer.ExpLog.LogExistsUnique := by
  intro N x hx
  have hx' : 0 < realEquiv N.R x := (pos_iff N x).1 hx
  refine ⟨(realEquiv N.R).symm (Real.log (realEquiv N.R x)), ?_, fun y hy => exp_injective N ?_⟩
  · apply realEquiv_injective N
    rw [exp_eq, OrderRingIso.apply_symm_apply, Real.exp_log hx']
  · apply realEquiv_injective N
    rw [exp_eq, exp_eq, OrderRingIso.apply_symm_apply, Real.exp_log hx', ← exp_eq, hy]

/-- **Bridge: the book's `log` is `Real.log`**, transported along `realEquiv N.R`. -/
theorem log_eq [c : TheoryLayer.ExpLog.Claims] (x : N.R) (hx : 0 < x) :
    realEquiv N.R (TheoryLayer.ExpLog.log N x hx) = Real.log (realEquiv N.R x) := by
  have h : TheoryLayer.ExpLog.exp N (TheoryLayer.ExpLog.log N x hx) = x :=
    the_spec (P := fun y => TheoryLayer.ExpLog.exp N y = x) (c.logExistsUnique N x hx)
  have h' := congrArg (realEquiv N.R) h
  rw [exp_eq] at h'
  rw [← h', Real.log_exp]

/-- **Bridge: the book's real powers are Mathlib's `Real.rpow`**, transported along `realEquiv N.R`. -/
theorem rpow_eq [TheoryLayer.ExpLog.Claims] (x : N.R) (hx : 0 < x) (a : N.R) :
    realEquiv N.R (TheoryLayer.ExpLog.rpow N x hx a) = realEquiv N.R x ^ realEquiv N.R a := by
  have hx' : 0 < realEquiv N.R x := (pos_iff N x).1 hx
  show realEquiv N.R (TheoryLayer.ExpLog.exp N (a * TheoryLayer.ExpLog.log N x hx)) = _
  rw [exp_eq, map_mul, log_eq, Real.rpow_def_of_pos hx', mul_comm]

end Transport

/-- The claims of the book `TheoryLayer.Books.ExpLog`. -/
theorem claims : TheoryLayer.ExpLog.Claims where
  expExistsUnique := expExistsUnique
  logExistsUnique := @logExistsUnique claims1

end TheoryLayer.Proofs.ExpLog
