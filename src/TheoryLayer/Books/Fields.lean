import TheoryLayer.Books.Sets

/-!
# Book: fields and finite sums

This book builds on the books `Numbers` and `Sets` and imports nothing else.

* **Fields.** A field is a type with operations `0`, `1`, `+`, `-`, `*` satisfying the axioms of a field. One writes
  `variable {K : Type} [Field K]` for "let `K` be a field".
* **Sums.** `IsSum f s` says that `s` is the sum of the values of a function `f` on a finite set `A`: `s = σ(A)` for
  a function `σ` on the subsets of `A` such that `σ(∅) = 0` and `σ(S ∪ {x}) = σ(S) + f(x)` whenever `x ∉ S`.

The claims say that the real and the complex numbers form fields, and that sums exist and are unique.

After the claims, and assuming them, the book defines the sum `∑ x, f x`: *the* `s` with `IsSum f s`.
-/

namespace TheoryLayer.Fields

/-- `∑ x, t` is the sum of the values `t` over all `x` in a finite set (see `sum` at the end of the book). -/
scoped syntax "∑ " ident ", " term:67 : term
scoped macro_rules
  | `(∑ $x:ident, $t) => `($(Lean.mkIdent `TheoryLayer.Fields.sum) fun $x => $t)

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets

/-! ## Fields -/

/-- The operations `0`, `1`, `+`, `-`, `*` of `K` satisfy the axioms of a field: those of a commutative ring,
`0 ≠ 1`, and every non-zero element has an inverse. -/
structure IsField (K : Type) [Arithmetic K] : Prop where
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + 0 = a
  add_neg : ∀ a : K, a + -a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * 1 = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_ne_one : ¬ (0 : K) = 1
  exists_inv : ∀ a : K, ¬ a = 0 → ∃ b, a * b = 1

/-- **A field**: a type with operations `0`, `1`, `+`, `-`, `*` which satisfy `IsField`. One writes
`variable {K : Type} [Field K]` for "let `K` be a field". -/
class Field (K : Type) extends Arithmetic K where
  isField : IsField K

/-! ## Sums, as a property -/

section

variable {K : Type} [Field K]

/-- `σ` gives the sums of the values of `f` over the subsets of `A`: the sum over the empty subset is `0`, and adding
an element `x` which is not in `S` adds `f x`. -/
noncomputable def IsSubsetSums {A : Type} (f : A → K) (σ : Subset A → K) : Prop :=
  σ empty = 0 ∧ ∀ (S : Subset A) (x : A), ¬ x ∈ S → σ (adjoin x S) = σ S + f x

/-- **`s` is the sum of the values of `f` over the finite set `A`**: `A` is finite, and `s` is the value at the whole
of `A` of a function `σ` giving the sums over the subsets of `A`. -/
noncomputable def IsSum {A : Type} (f : A → K) (s : K) : Prop :=
  IsFinite A ∧ ∃ σ, IsSubsetSums f σ ∧ σ univ = s

end

/-! ## Claims -/

/-- The real numbers form a field. -/
noncomputable def RealsField : Prop := ∀ (R : Type) [Reals R], IsField R

/-- The complex numbers form a field. -/
noncomputable def ComplexField : Prop := ∀ (R : Type) [Reals R], IsField (Complex R)

/-- The sum of the values of a function over a finite set exists and is unique. -/
noncomputable def SumExistsUnique : Prop := ∀ (K : Type) [Field K] (A : Type) (f : A → K), IsFinite A → ∃! s, IsSum f s

/-- What this book claims and does not prove. -/
class Claims : Prop where
  realsField : RealsField
  complexField : ComplexField
  sumExistsUnique : SumExistsUnique

/-! ## The sum

From here on the claims of this book are assumed. -/

/-- **The sum** of the values of `f` over the finite set `A`, written `∑ x, f x`: the `s` with `IsSum f s`. -/
noncomputable def sum [claims : Claims] {K : Type} [Field K] {A : Type} [finite : Finite A] (f : A → K) : K :=
  the (claims.sumExistsUnique K A f finite.isFinite)

end TheoryLayer.Fields
