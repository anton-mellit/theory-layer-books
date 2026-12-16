import TheoryLayer.Books.Logic

/-!
# Book: numbers

This book builds on the book `Logic` and imports nothing else. It is the first part of the book `Foundations` (the one
used for the statement of the Riemann hypothesis), copied here so that other books can build on it. There are two
changes. For each kind of structure there is a statement (`IsOrderedRing`, `IsIntegers`, `IsReals`) and the
corresponding assumption (`OrderedRing`, `Integers`, `Reals`). And the notation is `scoped` instead of `local`: a later
book that writes `open TheoryLayer.Numbers` uses the same notation without declaring it again. The book contains:

* the notation `0`, `1`, `+`, `-`, `*`, `<`, `≤`, redefined for this book's own structures;
* the integers: an ordered commutative ring in which every non-empty set of positive elements has a least one;
* the real numbers: an ordered field in which every non-empty set bounded above has a least upper bound;
* the complex numbers: pairs of real numbers.

The claims say that a number system exists and that the integers, the real numbers and the inclusion of the integers
into the real numbers are unique.
-/

namespace TheoryLayer.Numbers

open TheoryLayer.Logic

/-! ## Arithmetic and its notation

The symbols `0`, `1`, `+`, `-`, `*`, `<`, `≤` are redefined here. In this file they do not have the meaning of
Lean's library: they stand for the operations of the structures below, and nothing else. -/

/-- A type with two elements `zero`, `one` and operations `add`, `neg`, `mul`. -/
class Arithmetic (A : Type) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A

/-- A type with a relation `lt`. -/
class Order (A : Type) where
  lt : A → A → Prop

scoped infixl:65 (priority := high) " + " => Arithmetic.add
scoped infixl:70 (priority := high) " * " => Arithmetic.mul
scoped prefix:75 (priority := high) "-" => Arithmetic.neg
/-- `a - b` is `a + (-b)`. -/
scoped notation:65 (priority := high) a:65 " - " b:66 => Arithmetic.add a (Arithmetic.neg b)
scoped infix:50 (priority := high) " < " => Order.lt
/-- `a ≤ b` means `a < b` or `a = b`. -/
scoped notation:50 (priority := high) a:51 " ≤ " b:51 => (Order.lt a b ∨ a = b)

/-- `0` is `Arithmetic.zero` and `1` is `Arithmetic.one`. -/
scoped macro_rules
  | `(0) => `(Arithmetic.zero)
  | `(1) => `(Arithmetic.one)

/-! ## Ordered rings

A convention of these books: `IsOrderedRing A` is a statement, and `OrderedRing A` is the same statement in the form
of an assumption, so that one writes `variable {A : Type} [OrderedRing A]` for "let `A` be an ordered ring".
Likewise for `IsIntegers` and `Integers`, `IsReals` and `Reals`, and in the later books. -/

/-- The operations and the order of `A` satisfy the axioms of an ordered commutative ring. -/
structure IsOrderedRing (A : Type) [Arithmetic A] [Order A] : Prop where
  add_assoc : ∀ a b c : A, a + b + c = a + (b + c)
  add_comm : ∀ a b : A, a + b = b + a
  add_zero : ∀ a : A, a + 0 = a
  add_neg : ∀ a : A, a + -a = 0
  mul_assoc : ∀ a b c : A, a * b * c = a * (b * c)
  mul_comm : ∀ a b : A, a * b = b * a
  mul_one : ∀ a : A, a * 1 = a
  mul_add : ∀ a b c : A, a * (b + c) = a * b + a * c
  lt_irrefl : ∀ a : A, ¬ a < a
  lt_trans : ∀ a b c : A, a < b → b < c → a < c
  lt_total : ∀ a b : A, a < b ∨ a = b ∨ b < a
  add_lt_add : ∀ a b c : A, a < b → a + c < b + c
  mul_pos : ∀ a b : A, 0 < a → 0 < b → 0 < a * b
  zero_lt_one : (0 : A) < 1

/-- **An ordered commutative ring**: a type with operations `0`, `1`, `+`, `-`, `*` and an order `<` which satisfy
`IsOrderedRing`. -/
class OrderedRing (A : Type) extends Arithmetic A, Order A where
  isOrderedRing : IsOrderedRing A

/-- `Z` has the properties of the integers: it is an ordered commutative ring in which every non-empty set of
positive elements has a least element. -/
structure IsIntegers (Z : Type) [Arithmetic Z] [Order Z] : Prop where
  isOrderedRing : IsOrderedRing Z
  wellOrdered : ∀ S : Z → Prop, (∃ n, S n) → (∀ n, S n → 0 < n) → ∃ m, S m ∧ ∀ n, S n → m ≤ n

/-- **The integers**: a type with operations and an order which satisfy `IsIntegers`. -/
class Integers (Z : Type) extends Arithmetic Z, Order Z where
  isIntegers : IsIntegers Z

/-- `R` has the properties of the real numbers: it is an ordered field in which every non-empty set bounded above
has a least upper bound. -/
structure IsReals (R : Type) [Arithmetic R] [Order R] : Prop where
  isOrderedRing : IsOrderedRing R
  /-- Every non-zero element has an inverse. -/
  exists_inv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1
  /-- Every non-empty set bounded above has a least upper bound. -/
  complete : ∀ S : R → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
    ∃ c, (∀ x, S x → x ≤ c) ∧ ∀ b, (∀ x, S x → x ≤ b) → c ≤ b

/-- **The real numbers**: a type with operations and an order which satisfy `IsReals`. -/
class Reals (R : Type) extends Arithmetic R, Order R where
  isReals : IsReals R

/-- **A number system**: integers, real numbers, and the inclusion of the integers into the real numbers. -/
structure NumberSystem where
  /-- The integers. -/
  Z : Type
  /-- The real numbers. -/
  R : Type
  [integers : Integers Z]
  [reals : Reals R]
  /-- The inclusion `ℤ → ℝ`. -/
  cast : Z → R
  cast_one : cast 1 = 1
  cast_add : ∀ m n, cast (m + n) = cast m + cast n

attribute [instance] NumberSystem.integers NumberSystem.reals

/-! ## Complex numbers -/

/-- **The complex numbers** over the real numbers `R`: pairs `(re, im)`. -/
structure Complex (R : Type) where
  re : R
  im : R

namespace Complex

variable {R : Type} [Reals R]

/-- A real number as a complex number. -/
noncomputable def ofReal (x : R) : Complex R := ⟨x, 0⟩

/-- Arithmetic of complex numbers: `(a, b) + (c, d) = (a + c, b + d)`, `-(a, b) = (-a, -b)`,
`(a, b) * (c, d) = (a c - b d, a d + b c)`, with `0 = (0, 0)` and `1 = (1, 0)`. -/
noncomputable instance : Arithmetic (Complex R) where
  zero := ofReal 0
  one := ofReal 1
  add z w := ⟨z.re + w.re, z.im + w.im⟩
  neg z := ⟨-z.re, -z.im⟩
  mul z w := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- The square of the absolute value: `|z|² = re² + im²`. -/
noncomputable def normSq (z : Complex R) : R := z.re * z.re + z.im * z.im

end Complex

/-- The complex numbers of the number system `N`. -/
noncomputable abbrev NumberSystem.C (N : NumberSystem) : Type := Complex N.R

/-! ## Claims -/

/-- `f : A → B` is a ring homomorphism: `f 1 = 1`, `f (a + b) = f a + f b` and `f (a * b) = f a * f b`. -/
noncomputable def IsRingHom {A B : Type} [Arithmetic A] [Arithmetic B] (f : A → B) : Prop :=
  f 1 = 1 ∧ (∀ a b, f (a + b) = f a + f b) ∧ ∀ a b, f (a * b) = f a * f b

/-- The integers are unique: between any two models there is exactly one ring homomorphism. (Applied in both
directions, this gives an isomorphism: the composition is the only homomorphism from a model to itself, the
identity.) -/
noncomputable def IntegersUnique (N N' : NumberSystem) : Prop := ∃! f : N.Z → N'.Z, IsRingHom f

/-- The real numbers are unique: between any two models there is exactly one ring homomorphism. -/
noncomputable def RealsUnique (N N' : NumberSystem) : Prop := ∃! f : N.R → N'.R, IsRingHom f

/-- The inclusion of the integers into the real numbers is unique. -/
noncomputable def CastUnique (N : NumberSystem) : Prop :=
  ∀ f : N.Z → N.R, f 1 = 1 → (∀ m n, f (m + n) = f m + f n) → f = N.cast

/-- What this book claims and does not prove: a number system exists, and the integers, the real numbers and the
inclusion of the integers into the real numbers are unique. -/
class Claims : Prop where
  numbersExist : Nonempty NumberSystem
  integersUnique : ∀ N N', IntegersUnique N N'
  realsUnique : ∀ N N', RealsUnique N N'
  castUnique : ∀ N, CastUnique N

end TheoryLayer.Numbers
