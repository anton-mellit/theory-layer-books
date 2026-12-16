import TheoryLayer.Books.Arithmetic
import TheoryLayer.Books.Fields

/-!
# Book: series of real numbers and one-sided limits

This book builds on the books `Numbers`, `Sets`, `Fields`, `ExpLog` and `Arithmetic` and imports nothing else. **It
assumes the first claims of the book `Arithmetic`** (intervals of integers are finite) and the claims of the book
`Fields` (finite sums).

* **Absolutely convergent series** `a(m) + a(m + 1) + …` of real numbers, with sum `L`: the partial sums
  `a(m) + … + a(n)` tend to `L`, and the partial sums of `|a(m)| + |a(m + 1)| + …` are bounded.
* **Dirichlet terms** `n⁻ˢ` for real `s` and integers `n ≥ 1`: the real numbers `t(n)` with `t(n) exp(s y) = 1`
  whenever `exp y = n`.
* **One-sided limits**: `f(s)` tends to `L` as `s` decreases to `a`.
-/

namespace TheoryLayer.Series

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.ExpLog

/-! **The assumptions of this book**: intervals of integers are finite, and finite sums exist. -/
section

variable [fields : Fields.Claims] [ExpLog.Claims1] [Arithmetic.Claims1] (N : NumberSystem)

/-- The real numbers of a number system are a field. This states a fact about the operations which the real numbers
already have; it chooses nothing. -/
noncomputable instance : Field N.R := ⟨fields.realsField N.R⟩

/-- **The series `a(m) + a(m + 1) + …` converges absolutely, with sum `L`**: for every `ε > 0` the partial sums
`a(m) + … + a(n)` satisfy `(a(m) + … + a(n) − L)² < ε` for all sufficiently large `n`, and there are `r(k) ≥ 0` with
`r(k)² = a(k)²` (the absolute values) whose partial sums are bounded. -/
noncomputable def HasAbsoluteSum (m : N.Z) (a : N.Z → N.R) (L : N.R) : Prop :=
  (∀ ε : N.R, 0 < ε → ∃ n₀ : N.Z, ∀ n : N.Z, n₀ ≤ n →
    (sum (fun k : Elem (Interval N m n) => a k.val) - L) * (sum (fun k : Elem (Interval N m n) => a k.val) - L) < ε) ∧
  ∃ (r : N.Z → N.R) (B : N.R), (∀ k, 0 ≤ r k ∧ r k * r k = a k * a k) ∧
    ∀ n : N.Z, sum (fun k : Elem (Interval N m n) => r k.val) ≤ B

/-- **`t(n) = n⁻ˢ`** for the integers `n ≥ 1` and a real number `s`: `t(n) exp(s y) = 1` whenever `exp y = n`. -/
noncomputable def IsDirichletTerms (s : N.R) (t : N.Z → N.R) : Prop :=
  ∀ (n : N.Z) (y : N.R), 0 < n → exp N y = N.cast n → t n * exp N (s * y) = 1

/-- **`f(s)` tends to `L` as `s` decreases to `a`**: for every `ε > 0` there is `δ > 0` with `(f(s) − L)² < ε` for
`a < s < a + δ`. -/
noncomputable def TendsToFromAbove (f : N.R → N.R) (a L : N.R) : Prop :=
  ∀ ε : N.R, 0 < ε → ∃ δ : N.R, 0 < δ ∧ ∀ s : N.R, a < s → s < a + δ → (f s - L) * (f s - L) < ε

end

end TheoryLayer.Series
