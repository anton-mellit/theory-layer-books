import TheoryLayer.Books.Numbers

/-!
# Book: the real exponential function and the logarithm

This book builds on the book `Numbers` and imports nothing else.

* **The exponential function** `exp` of the real numbers is characterised by `exp (x + y) = exp x · exp y` and
  `exp x ≥ 1 + x` for every real `x`. (These two properties determine it: the second gives `exp` near `0` up to second
  order, and the first propagates it.)
* **The logarithm** of a real number `x > 0` is the real number `y` with `exp y = x`.
* **Real powers**: `xᵃ = exp (a log x)` for real numbers `x > 0` and `a`.

The first claim says that there is exactly one exponential function; the book then defines `exp`. The second claim
says that every positive real number has exactly one logarithm; the book then defines `log` and the real powers.
-/

namespace TheoryLayer.ExpLog

open TheoryLayer.Logic
open TheoryLayer.Numbers

/-! ## The exponential function -/

section

variable (N : NumberSystem)

/-- **`E` is the exponential function** of the real numbers: `E (x + y) = E x · E y` and `E x ≥ 1 + x` for all real
numbers `x` and `y`. -/
noncomputable def IsExp (E : N.R → N.R) : Prop := (∀ x y, E (x + y) = E x * E y) ∧ ∀ x, 1 + x ≤ E x

end

/-- There is exactly one exponential function. -/
noncomputable def ExpExistsUnique : Prop := ∀ N : NumberSystem, ∃! E, IsExp N E

/-- **The first claims of this book.** -/
class Claims1 : Prop where
  expExistsUnique : ExpExistsUnique

/-! From here on the first claims are assumed. -/

section

variable [c : Claims1] (N : NumberSystem)

/-- **The exponential function** `exp`. -/
noncomputable def exp : N.R → N.R := the (c.expExistsUnique N)

end

/-- **Every positive real number has exactly one logarithm**: for `x > 0` there is exactly one real `y` with
`exp y = x`. -/
noncomputable def LogExistsUnique [Claims1] : Prop := ∀ (N : NumberSystem) (x : N.R), 0 < x → ∃! y, exp N y = x

/-- What this book claims and does not prove: the exponential function and the logarithms exist and are unique. -/
class Claims : Prop extends expLog1 : TheoryLayer.ExpLog.Claims1 where
  logExistsUnique : LogExistsUnique

/-! ## The logarithm and real powers

From here on the claims of this book are assumed. -/

section

variable [c : Claims] (N : NumberSystem)

/-- **The logarithm** `log x` of a real number `x > 0`. -/
noncomputable def log (x : N.R) (hx : 0 < x) : N.R := the (c.logExistsUnique N x hx)

/-- **The real power** `xᵃ = exp (a log x)`, for real numbers `x > 0` and `a`. -/
noncomputable def rpow (x : N.R) (hx : 0 < x) (a : N.R) : N.R := exp N (a * log N x hx)

end

end TheoryLayer.ExpLog
