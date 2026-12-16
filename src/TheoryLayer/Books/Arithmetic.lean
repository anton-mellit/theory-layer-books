import TheoryLayer.Books.Sets
import TheoryLayer.Books.ExpLog

/-!
# Book: arithmetic of the integers

This book builds on the books `Numbers`, `Sets` and `ExpLog` and imports nothing else.

* **Divisibility and congruences**: `m` divides `n`; `a ≡ b (mod M)`; coprime integers; primes; powers of a prime.
* **Intervals** of integers `{m, …, n}` are finite (a first claim of this book), so sums over them are defined.
* **The Legendre symbol** `(n/d)`, for a prime `d` only: `0` if `d` divides `n`, `1` if `n` is a non-zero square
  modulo `d`, and `−1` otherwise.
* **The von Mangoldt function** `Λ`: `Λ(n) = log p` if `n` is a power `pᵏ`, `k ≥ 1`, of a prime `p`, and `Λ(n) = 0`
  otherwise.
* **Euler's totient** `φ(M)`: the number of integers `1 ≤ n ≤ M` coprime to `M`.

The claims say that intervals are finite, and that the Legendre symbol, the von Mangoldt function and the totient
exist and are unique. Assuming them, the book defines `legendre d`, `vonMangoldt` and `totient M`.
-/

namespace TheoryLayer.Arithmetic

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.ExpLog

/-! ## Divisibility, congruences, primes -/

section

variable (N : NumberSystem)

/-- `m` divides `n`: `n = m k` for an integer `k`. -/
noncomputable def Divides (m n : N.Z) : Prop := ∃ k : N.Z, n = m * k

/-- `a ≡ b (mod M)`: `M` divides `a − b`. -/
noncomputable def Congruent (M a b : N.Z) : Prop := Divides N M (a - b)

/-- `a` and `b` are coprime: their only common divisors are `1` and `−1`. -/
noncomputable def Coprime (a b : N.Z) : Prop := ∀ e : N.Z, Divides N e a → Divides N e b → e = 1 ∨ e = -1

/-- **`p` is a prime**: `p > 1`, and the only positive divisors of `p` are `1` and `p`. -/
noncomputable def IsPrime (p : N.Z) : Prop := 1 < p ∧ ∀ e : N.Z, 0 < e → Divides N e p → e = 1 ∨ e = p

/-- `q k = pᵏ` for `k ≥ 0`: `q 0 = 1` and `q (k + 1) = q k · p`. -/
noncomputable def IsIntPowers (p : N.Z) (q : N.Z → N.Z) : Prop := q 0 = 1 ∧ ∀ k : N.Z, 0 ≤ k → q (k + 1) = q k * p

/-- **`n` is a power of `p`**: `n = pᵏ` for an integer `k ≥ 1`. -/
noncomputable def IsPowerOf (n p : N.Z) : Prop := ∃ q, IsIntPowers N p q ∧ ∃ k : N.Z, 0 < k ∧ q k = n

end

/-! ## Intervals are finite -/

/-- Every interval of integers `{m, …, n}` is finite (it is empty if `n < m`). -/
noncomputable def IntervalFinite : Prop := ∀ (N : NumberSystem) (m n : N.Z), IsFinite (Elem (Interval N m n))

/-- **The first claims of this book.** -/
class Claims1 : Prop where
  intervalFinite : IntervalFinite

/-- Intervals of integers are finite sets. -/
noncomputable instance [c : TheoryLayer.Arithmetic.Claims1] {N : NumberSystem} {m n : N.Z} : Finite
    (Elem (Interval N m n)) :=
  ⟨c.intervalFinite N m n⟩

/-! ## The Legendre symbol, the von Mangoldt function and the totient -/

section

variable [ExpLog.Claims1] (N : NumberSystem)

/-- **`χ` is the Legendre symbol modulo `d`**: `d` is a prime; `χ(n) = 0` if `d` divides `n`; `χ(n) = 1` if `d` does
not divide `n` and `n ≡ a² (mod d)` for an integer `a`; and `χ(n) = −1` otherwise. -/
noncomputable def IsLegendreSymbol (d : N.Z) (χ : N.Z → N.Z) : Prop :=
  IsPrime N d ∧ ∀ n : N.Z,
    (Divides N d n → χ n = 0) ∧
    (¬ Divides N d n → (∃ a, Congruent N d n (a * a)) → χ n = 1) ∧
    (¬ Divides N d n → (¬ ∃ a, Congruent N d n (a * a)) → χ n = -1)

/-- **`Λ` is the von Mangoldt function**: for `n ≥ 1`, `Λ(n)` is the logarithm of `p` (the real number whose
exponential is `p`) if `n` is a power `pᵏ`, `k ≥ 1`, of a prime `p`, and `0` otherwise; and `Λ(n) = 0` for `n ≤ 0`. -/
noncomputable def IsVonMangoldt (Λ : N.Z → N.R) : Prop :=
  (∀ n p : N.Z, IsPrime N p → IsPowerOf N n p → exp N (Λ n) = N.cast p) ∧
    (∀ n : N.Z, 0 < n → (¬ ∃ p, IsPrime N p ∧ IsPowerOf N n p) → Λ n = 0) ∧
    ∀ n : N.Z, n ≤ 0 → Λ n = 0

/-- **`t` is Euler's totient `φ(M)`**: the set of integers `1 ≤ n ≤ M` coprime to `M` has `t` elements. -/
noncomputable def IsTotient (M t : N.Z) : Prop := HasSize N (Elem fun n => n ∈ Interval N 1 M ∧ Coprime N n M) t

end

/-! ## Claims -/

section

variable [ExpLog.Claims1] (N : NumberSystem)

/-- Every prime has exactly one Legendre symbol. -/
noncomputable def LegendreExistsUnique : Prop := ∀ d : N.Z, IsPrime N d → ∃! χ, IsLegendreSymbol N d χ

/-- There is exactly one von Mangoldt function. -/
noncomputable def VonMangoldtExistsUnique : Prop := ∃! Λ, IsVonMangoldt N Λ

/-- Every integer `M ≥ 1` has exactly one totient. -/
noncomputable def TotientExistsUnique : Prop := ∀ M : N.Z, 0 < M → ∃! t, IsTotient N M t

end

/-- What this book claims and does not prove, in every number system: intervals are finite; the Legendre symbol of a
prime, the von Mangoldt function and the totient of an integer `M ≥ 1` exist and are unique. It includes the claims of
the books `Sets` and `ExpLog`, which it assumes. -/
class Claims : Prop extends arithmetic1 : TheoryLayer.Arithmetic.Claims1, sets : Sets.Claims,
    expLog : ExpLog.Claims where
  legendreExistsUnique : ∀ N, LegendreExistsUnique N
  vonMangoldtExistsUnique : ∀ N, VonMangoldtExistsUnique N
  totientExistsUnique : ∀ N, TotientExistsUnique N

/-! ## The functions

From here on the claims of this book are assumed. -/

section

variable [c : TheoryLayer.Arithmetic.Claims] (N : NumberSystem)

/-- **The Legendre symbol** `(n/d)` modulo a prime `d`. -/
noncomputable def legendre (d : N.Z) (hd : IsPrime N d) : N.Z → N.Z := the (c.legendreExistsUnique N d hd)

/-- **The von Mangoldt function** `Λ`. -/
noncomputable def vonMangoldt : N.Z → N.R := the (c.vonMangoldtExistsUnique N)

/-- **Euler's totient** `φ(M)` of an integer `M ≥ 1`. -/
noncomputable def totient (M : N.Z) (hM : 0 < M) : N.Z := the (c.totientExistsUnique N M hM)

end

end TheoryLayer.Arithmetic
