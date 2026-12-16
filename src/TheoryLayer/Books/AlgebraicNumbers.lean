import TheoryLayer.Books.UnitaryGroup
import TheoryLayer.Books.Arithmetic

/-!
# Book: algebraic numbers, their conjugates and their absolute values

This book builds on the earlier books and imports nothing else. **It assumes the claims of the books `Fields` and
`Arithmetic`.**

* **Rational and algebraic numbers.** A complex number `z` is rational if `n z = m` for integers `m` and `n ≠ 0`, and
  algebraic if it is a root of a non-zero polynomial with integer coefficients: `c₁ z^{e₁} + … + c_k z^{e_k} = 0` for
  distinct exponents `eᵢ ≥ 0` and integers `cᵢ`, not all `0`.
* **Automorphisms of `ℂ`**: bijections `σ` of the complex numbers with `σ(z + w) = σ z + σ w` and
  `σ(z w) = σ z · σ w`. Complex conjugation is one; there are many others, which move the algebraic numbers among
  themselves.
* **`ℓ`-adic absolute values.** For a prime `ℓ`, an `ℓ`-adic absolute value is a function `v` from the complex numbers
  to the real numbers with `v(0) = 0`, `v(z) > 0` for `z ≠ 0`, `v(z w) = v(z) v(w)`, `v(z + w) ≤ max(v(z), v(w))` and
  `v(ℓ) = 1/ℓ`. A **place** is a prime together with an `ℓ`-adic absolute value. (For a field isomorphism
  `ι : ℂ → ℚ̄_ℓ`, `z ↦ |ι(z)|_ℓ` is an `ℓ`-adic absolute value, and on the algebraic numbers every `ℓ`-adic absolute
  value arises in this way.) The conjugate place `ι ∘ c` is `z ↦ v(z̄)`.
* **Height bounds.** A family `u = (u_ι)` of non-zero complex numbers, one for each place, has height at most `C` if
  there are a non-zero `a₀` and real numbers `α`, `c_ℓ` with `|σ a₀| ≤ e^α` for every automorphism `σ`,
  `|a₀ u_ι|_ι ≤ e^{c_ℓ}` at every place `ι` above `ℓ`, and `α + ∑_{ℓ ≤ X} c_ℓ ≤ C` for all sufficiently large `X`, the
  sum running over the primes.

The claims: rational numbers are algebraic; sums, products, negatives, inverses and conjugates of algebraic numbers
are algebraic; automorphisms of `ℂ` (complex conjugation among them) map algebraic numbers to algebraic numbers; every
prime has an `ℓ`-adic absolute value, and the conjugate of one is one; and a non-zero algebraic number has absolute
value `1` at all places above all but finitely many primes.
-/

namespace TheoryLayer.AlgebraicNumbers

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.ExpLog
open TheoryLayer.Arithmetic
open TheoryLayer.UnitaryGroup

/-! **The assumptions of this book**: the claims of the books `Fields` and `Arithmetic` hold. -/
section

variable [fields : Fields.Claims] [ExpLog.Claims1] [Arithmetic.Claims1]

/-- The real numbers of a number system are a field. This states a fact about the operations which the real numbers
already have; it chooses nothing. -/
noncomputable instance (N : NumberSystem) : Field N.R := ⟨fields.realsField N.R⟩

section

variable (N : NumberSystem)

/-! ## Rational and algebraic numbers -/

/-- The integer `n` as a complex number. -/
noncomputable def toC (n : N.Z) : N.C := Complex.ofReal (N.cast n)

/-- `q k = zᵏ` for `k ≥ 0`: `q 0 = 1` and `q (k + 1) = q k · z`. -/
noncomputable def IsNatPowers (z : N.C) (q : N.Z → N.C) : Prop := q 0 = 1 ∧ ∀ k : N.Z, 0 ≤ k → q (k + 1) = q k * z

/-- **`z` is rational**: `n z = m` for integers `m` and `n ≠ 0`. -/
noncomputable def IsRational (z : N.C) : Prop := ∃ m n : N.Z, ¬ n = 0 ∧ toC N n * z = toC N m

/-- **`z` is algebraic**: `∑ᵢ cᵢ z^{eᵢ} = 0` for a finite set of indices `i`, distinct exponents `eᵢ ≥ 0` and integer
coefficients `cᵢ`, not all `0`. -/
noncomputable def IsAlgebraic (z : N.C) : Prop :=
  ∃ (I : Type) (_ : Finite I) (e c : I → N.Z) (q : N.Z → N.C), IsNatPowers N z q ∧ Injective e ∧ (∀ i, 0 ≤ e i) ∧
    (∃ i, ¬ c i = 0) ∧ (∑ i, toC N (c i) * q (e i)) = 0

/-! ## Automorphisms of the complex numbers -/

/-- **`σ` is an automorphism of the complex numbers**: a bijection with `σ(z + w) = σ z + σ w` and
`σ(z w) = σ z · σ w`. -/
noncomputable def IsAutomorphism (σ : N.C → N.C) : Prop :=
  Bijective σ ∧ (∀ z w, σ (z + w) = σ z + σ w) ∧ ∀ z w, σ (z * w) = σ z * σ w

/-! ## Places -/

/-- **`v` is an `ℓ`-adic absolute value**: `ℓ` is a prime, `v(0) = 0`, `v(z) > 0` for `z ≠ 0`, `v(z w) = v(z) v(w)`,
`v(z + w) ≤ max(v(z), v(w))`, and `v(ℓ) · ℓ = 1`. -/
noncomputable def IsAdicAbsoluteValue (ℓ : N.Z) (v : N.C → N.R) : Prop :=
  IsPrime N ℓ ∧ v 0 = 0 ∧ (∀ z, ¬ z = 0 → 0 < v z) ∧ (∀ z w, v (z * w) = v z * v w) ∧
    (∀ z w, v (z + w) ≤ v z ∨ v (z + w) ≤ v w) ∧ v (toC N ℓ) * N.cast ℓ = 1

/-- **A place**: a prime `ℓ` (its `fst`) together with an `ℓ`-adic absolute value (its `snd`). -/
noncomputable abbrev Place : Type := Elem fun p : Pair N.Z (N.C → N.R) => IsAdicAbsoluteValue N p.fst p.snd

/-- The prime `ℓ` below the place `ι`. -/
noncomputable def Place.prime (ι : Place N) : N.Z := ι.val.fst

/-- The absolute value `z ↦ |z|_ι` of the place `ι`. -/
noncomputable def Place.abs (ι : Place N) : N.C → N.R := ι.val.snd

/-- **`ι'` is the conjugate place `ι ∘ c`** of `ι`: the same prime, and `|z|_{ι'} = |z̄|_ι`. -/
noncomputable def IsConjugatePlace (ι ι' : Place N) : Prop :=
  Place.prime N ι' = Place.prime N ι ∧ ∀ z, Place.abs N ι' z = Place.abs N ι (conj z)

/-! ## Height bounds -/

/-- **The family `u` has height at most `C`** (a pointwise bound): every `u_ι` is non-zero, and there are a non-zero
complex `a₀` and real numbers `α` and `c_ℓ` such that `|σ a₀|² ≤ e^{2α}` for every automorphism `σ`,
`|a₀ u_ι|_ι ≤ e^{c_ℓ}` at every place `ι` above `ℓ`, and `α + ∑ c_ℓ ≤ C`, the sum running over the primes `ℓ ≤ X`, for
all sufficiently large `X`. -/
noncomputable def IsHeightBound (u : Place N → N.C) (C : N.R) : Prop :=
  (∀ ι, ¬ u ι = 0) ∧
  ∃ (a₀ : N.C) (α : N.R) (c : N.Z → N.R), ¬ a₀ = 0 ∧
    (∀ σ, IsAutomorphism N σ → Complex.normSq (σ a₀) ≤ exp N (α + α)) ∧
    (∀ ι : Place N, Place.abs N ι (a₀ * u ι) ≤ exp N (c (Place.prime N ι))) ∧
    ∃ X₀ : N.Z, ∀ X : N.Z, X₀ ≤ X →
      α + sum (fun ℓ : Elem (Interval N 1 X) => if IsPrime N ℓ.val then c ℓ.val else 0) ≤ C

end

end

/-! ## Claims -/

section

variable [Fields.Claims] [ExpLog.Claims1] [Arithmetic.Claims1] (N : NumberSystem)

/-- Rational numbers are algebraic. -/
noncomputable def RationalAlgebraic : Prop := ∀ z : N.C, IsRational N z → IsAlgebraic N z

/-- Sums, products, negatives, inverses and complex conjugates of algebraic numbers are algebraic. -/
noncomputable def AlgebraicSubfield : Prop :=
  (∀ z w : N.C, IsAlgebraic N z → IsAlgebraic N w → IsAlgebraic N (z + w) ∧ IsAlgebraic N (z * w)) ∧
  (∀ z : N.C, IsAlgebraic N z → IsAlgebraic N (-z) ∧ IsAlgebraic N (conj z)) ∧
  ∀ z w : N.C, IsAlgebraic N z → z * w = 1 → IsAlgebraic N w

/-- Complex conjugation is an automorphism, and automorphisms map algebraic numbers to algebraic numbers. -/
noncomputable def AutomorphismsAlgebraic : Prop :=
  IsAutomorphism N conj ∧ ∀ σ z, IsAutomorphism N σ → IsAlgebraic N z → IsAlgebraic N (σ z)

/-- Every prime `ℓ` has an `ℓ`-adic absolute value, and `z ↦ v(z̄)` is one whenever `v` is. -/
noncomputable def PlacesExist : Prop :=
  (∀ ℓ : N.Z, IsPrime N ℓ → ∃ v, IsAdicAbsoluteValue N ℓ v) ∧
    ∀ ℓ v, IsAdicAbsoluteValue N ℓ v → IsAdicAbsoluteValue N ℓ (fun z => v (conj z))

/-- A non-zero algebraic number has absolute value `1` at every place above every sufficiently large prime. -/
noncomputable def AlmostAllUnits : Prop :=
  ∀ z : N.C, IsAlgebraic N z → ¬ z = 0 → ∃ X₀ : N.Z, ∀ ℓ v, IsAdicAbsoluteValue N ℓ v → X₀ < ℓ → v z = 1

end

/-- What this book claims and does not prove, in every number system. It includes the claims of the books `Fields`
and `Arithmetic`, which it assumes. -/
class Claims : Prop extends fields : Fields.Claims, arithmetic : Arithmetic.Claims where
  rationalAlgebraic : ∀ N, RationalAlgebraic N
  algebraicSubfield : ∀ N, AlgebraicSubfield N
  automorphismsAlgebraic : ∀ N, AutomorphismsAlgebraic N
  placesExist : ∀ N, PlacesExist N
  almostAllUnits : ∀ N, AlmostAllUnits N

end TheoryLayer.AlgebraicNumbers
