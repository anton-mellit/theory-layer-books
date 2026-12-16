import TheoryLayer.Books.LinearAlgebra

/-!
# Book: commutative rings, their finite sums and their matrices

This book builds on the books `Numbers`, `Sets`, `Fields` and `LinearAlgebra` and imports nothing else. From
`LinearAlgebra` it uses only the name `Matrix K I J` for the functions `I → J → K`; it assumes the claims of no other
book. It repeats, for a commutative ring, what the books `Fields` and `LinearAlgebra` say for a field.

* **Commutative rings.** A commutative ring is a type with operations `0`, `1`, `+`, `-`, `*` which satisfy the axioms
  of a commutative ring with unit (`0 = 1` is allowed: that is the ring with one element). One writes
  `variable {K : Type} [CommRing K]` for "let `K` be a commutative ring". Every field is a commutative ring.
* **Sums.** `IsRingSum f s` says that `s` is the sum of the values of a function `f` on a finite set `A`: `s = σ(A)`
  for a function `σ` on the subsets of `A` such that `σ(∅) = 0` and `σ(S ∪ {x}) = σ(S) + f(x)` whenever `x ∉ S`. This
  is the definition of the book `Fields`, for a commutative ring instead of a field.
* **Matrices** over a commutative ring, indexed by finite sets: the identity matrix, the product, inverses, and groups
  of matrices (sets of square matrices containing the identity and closed under products and inverses).

The first claim says that sums exist and are unique; the book then defines the sum `ringSum f`, and with it the product
of matrices. The further claims: the product of matrices is associative, with the identity matrix as neutral element,
and an invertible matrix has exactly one inverse. Assuming them, the book defines the inverse of an invertible matrix.
-/

namespace TheoryLayer.Rings

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra

/-! ## Commutative rings -/

/-- The operations `0`, `1`, `+`, `-`, `*` of `K` satisfy the axioms of a commutative ring with unit. -/
structure IsCommRing (K : Type) [Arithmetic K] : Prop where
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + 0 = a
  add_neg : ∀ a : K, a + -a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * 1 = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c

/-- **A commutative ring**: a type with operations `0`, `1`, `+`, `-`, `*` which satisfy `IsCommRing`. One writes
`variable {K : Type} [CommRing K]` for "let `K` be a commutative ring". -/
class CommRing (K : Type) extends Arithmetic K where
  isCommRing : IsCommRing K

/-- Every field is a commutative ring: the axioms of a commutative ring are among those of a field. This states a fact
about the operations which the field already has; it chooses nothing. -/
noncomputable instance {K : Type} [f : Field K] : CommRing K :=
  ⟨⟨f.isField.add_assoc, f.isField.add_comm, f.isField.add_zero, f.isField.add_neg, f.isField.mul_assoc,
    f.isField.mul_comm, f.isField.mul_one, f.isField.mul_add⟩⟩

/-! ## Sums, as a property -/

section

variable {K : Type} [CommRing K]

/-- `σ` gives the sums of the values of `f` over the subsets of `A`: the sum over the empty subset is `0`, and adding
an element `x` which is not in `S` adds `f x`. -/
noncomputable def IsRingSubsetSums {A : Type} (f : A → K) (σ : Subset A → K) : Prop :=
  σ empty = 0 ∧ ∀ (S : Subset A) (x : A), ¬ x ∈ S → σ (adjoin x S) = σ S + f x

/-- **`s` is the sum of the values of `f` over the finite set `A`**: `A` is finite, and `s` is the value at the whole
of `A` of a function `σ` giving the sums over the subsets of `A`. -/
noncomputable def IsRingSum {A : Type} (f : A → K) (s : K) : Prop :=
  IsFinite A ∧ ∃ σ, IsRingSubsetSums f σ ∧ σ univ = s

end

/-- The sum of the values of a function over a finite set exists and is unique, in every commutative ring. -/
noncomputable def RingSumExistsUnique : Prop :=
  ∀ (K : Type) [CommRing K] (A : Type) (f : A → K), IsFinite A → ∃! s, IsRingSum f s

/-- **The first claim of this book.** -/
class Claims1 : Prop where
  ringSumExistsUnique : RingSumExistsUnique

/-! ## The sum and matrices

From here on the first claim is assumed. -/

section

variable [c : TheoryLayer.Rings.Claims1] {K : Type} [CommRing K]

/-- **The sum** of the values of `f` over the finite set `A`: the `s` with `IsRingSum f s`. For a field this is the
sum `∑ x, f x` of the book `Fields`: the two definitions say the same. -/
noncomputable def ringSum {A : Type} [finite : Finite A] (f : A → K) : K :=
  the (c.ringSumExistsUnique K A f finite.isFinite)

/-! Here `I`, `J`, `L` are finite sets; matrices are those of the book `LinearAlgebra`, `Matrix K I J` being the
functions `I → J → K`. -/

variable {I J L : Type} [Finite I] [Finite J] [Finite L]

/-- **The identity matrix** indexed by `I`: its entry at `(i, j)` is `1` if `i = j` and `0` otherwise. -/
noncomputable def ringIdentity (I : Type) : Matrix K I I := fun i j => if i = j then 1 else 0

/-- **The product** `A B` of matrices: `(A B) i l = ∑ⱼ A i j * B j l`. -/
noncomputable def ringProduct (A : Matrix K I J) (B : Matrix K J L) : Matrix K I L :=
  fun i l => ringSum fun j => A i j * B j l

/-- **`B` is an inverse of `A`**: `A B` and `B A` are identity matrices. -/
noncomputable def IsRingInverse (A : Matrix K I J) (B : Matrix K J I) : Prop :=
  ringProduct A B = ringIdentity I ∧ ringProduct B A = ringIdentity J

/-- `A` is invertible: it has an inverse. -/
noncomputable def IsRingInvertible (A : Matrix K I J) : Prop := ∃ B, IsRingInverse A B

/-- **`G` is a group of matrices**: a set of square matrices which contains the identity matrix, and is closed under
products and inverses. -/
structure IsRingMatrixGroup (G : Subset (Matrix K I I)) : Prop where
  one_mem : ringIdentity I ∈ G
  mul_mem : ∀ g h, g ∈ G → h ∈ G → ringProduct g h ∈ G
  inv_mem : ∀ g, g ∈ G → ∃ h, h ∈ G ∧ IsRingInverse g h

end

/-! ## Claims on matrices -/

section

variable [TheoryLayer.Rings.Claims1]

/-- The product is associative: `(A B) C = A (B C)`. -/
noncomputable def RingProductAssociative : Prop :=
  ∀ (K : Type) [CommRing K] (I J L M : Type) [Finite J] [Finite L]
    (A : Matrix K I J) (B : Matrix K J L) (C : Matrix K L M),
    ringProduct (ringProduct A B) C = ringProduct A (ringProduct B C)

/-- The identity matrix is neutral: `1 A = A` and `A 1 = A`. -/
noncomputable def RingIdentityNeutral : Prop :=
  ∀ (K : Type) [CommRing K] (I J : Type) [Finite I] [Finite J] (A : Matrix K I J),
    ringProduct (ringIdentity I) A = A ∧ ringProduct A (ringIdentity J) = A

/-- An invertible matrix has exactly one inverse. -/
noncomputable def RingInverseExistsUnique : Prop :=
  ∀ (K : Type) [CommRing K] (I J : Type) [Finite I] [Finite J] (A : Matrix K I J),
    IsRingInvertible A → ∃! B, IsRingInverse A B

end

/-- What this book claims and does not prove: sums exist and are unique; the product of matrices is associative, with
the identity matrix as neutral element; an invertible matrix has exactly one inverse. -/
class Claims : Prop extends rings1 : TheoryLayer.Rings.Claims1 where
  ringProductAssociative : RingProductAssociative
  ringIdentityNeutral : RingIdentityNeutral
  ringInverseExistsUnique : RingInverseExistsUnique

/-! ## The inverse

From here on the claims of this book are assumed. -/

section

variable [c : TheoryLayer.Rings.Claims] {K : Type} [CommRing K] {I J : Type} [Finite I] [Finite J]

/-- **The inverse** of an invertible matrix `A`: the `B` with `IsRingInverse A B`. It is formed from the fact `h` that
`A` is invertible. -/
noncomputable def ringInverse (A : Matrix K I J) (h : IsRingInvertible A) : Matrix K J I :=
  the (c.ringInverseExistsUnique K I J A h)

end

end TheoryLayer.Rings
