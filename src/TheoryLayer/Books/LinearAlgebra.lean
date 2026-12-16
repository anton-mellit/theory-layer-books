import TheoryLayer.Books.Fields

/-!
# Book: linear algebra

This book builds on the books `Numbers`, `Sets` and `Fields` and imports nothing else.
**It assumes the claims of the book `Fields`**, so that the sum `∑ j, f j` of the book `Fields` is available.

The book is about matrices with entries in a field `K` and the vectors they act on. Vectors and matrices are indexed
by finite sets: a vector is a function `I → K`, and a matrix is a function `I → J → K`, where `[Field K]` says that
`K` is a field and `[Finite I]` that `I` is finite. Abstract vector spaces are not introduced.

The identity matrix has entries `1` on the diagonal and `0` elsewhere. The product of matrices, a matrix applied to a
vector and the trace are defined from the sum by the usual formulas.

The claims: the product is associative with the identity matrix as neutral element; the transpose of a product is the
product of the transposes in the opposite order; `A B` and `B A` have the same trace; an invertible matrix has exactly one inverse and is square.

After the claims, and assuming them, the book defines the inverse of an invertible matrix.
-/

namespace TheoryLayer.LinearAlgebra

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields

/-! **The assumption of this book**: the claims of the book `Fields` hold. -/
section

variable [Fields.Claims]

/-! ## Vectors and matrices -/

/-- A vector over `K` indexed by `I`: an element of `K` for each `i` in `I`. -/
noncomputable abbrev Vec (K : Type) (I : Type) : Type := I → K

/-- A matrix over `K` with rows indexed by `I` and columns indexed by `J`: an element of `K` for each `i` in `I` and
`j` in `J`. -/
noncomputable abbrev Matrix (K : Type) (I J : Type) : Type := I → J → K

/-! ## The operations

Here `K` is a field and `I`, `J`, `L` are finite sets. -/

section

variable {K : Type} [Field K] {I J L : Type} [Finite I] [Finite J] [Finite L]

/-- **The identity matrix** indexed by `I`: its entry at `(i, j)` is `1` if `i = j` and `0` otherwise. -/
noncomputable def identity (I : Type) : Matrix K I I := fun i j => if i = j then 1 else 0

/-- **The product** `A B` of matrices: `(A B) i l = ∑ j, A i j * B j l`. -/
noncomputable def product (A : Matrix K I J) (B : Matrix K J L) : Matrix K I L :=
  fun i l => ∑ j, A i j * B j l

/-- **The matrix `A` applied to the vector `v`**: `(A v) i = ∑ j, A i j * v j`. -/
noncomputable def apply (A : Matrix K I J) (v : Vec K J) : Vec K I :=
  fun i => ∑ j, A i j * v j

/-- **The trace** of a square matrix: the sum of its diagonal entries. -/
noncomputable def trace (A : Matrix K I I) : K := ∑ i, A i i

/-- **The transpose** `Aᵀ` of `A`: `Aᵀ j i = A i j`. -/
noncomputable def transpose (A : Matrix K I J) : Matrix K J I := fun j i => A i j

/-- **`B` is an inverse of `A`**: `A B` and `B A` are identity matrices. -/
noncomputable def IsInverse (A : Matrix K I J) (B : Matrix K J I) : Prop :=
  product A B = identity I ∧ product B A = identity J

/-- `A` is invertible: it has an inverse. -/
noncomputable def IsInvertible (A : Matrix K I J) : Prop := ∃ B, IsInverse A B

/-! ## Subspaces -/

/-- **`W` is a subspace** of the vectors indexed by `I`: it contains `0`, and it is closed under sums and under
multiplication by elements of `K`. -/
noncomputable def IsSubspace (W : Subset (Vec K I)) : Prop :=
  (fun _ => 0) ∈ W ∧
    (∀ v w, v ∈ W → w ∈ W → (fun i => v i + w i) ∈ W) ∧
    ∀ (a : K) v, v ∈ W → (fun i => a * v i) ∈ W

/-- **`W` is invariant under `A`**: `A` maps the vectors of `W` to vectors of `W`. -/
noncomputable def IsInvariant (A : Matrix K I I) (W : Subset (Vec K I)) : Prop :=
  ∀ v, v ∈ W → apply A v ∈ W

end

/-! ## Claims -/

/-- The product is associative: `(A B) C = A (B C)`. -/
noncomputable def ProductAssociative : Prop :=
  ∀ (K : Type) [Field K] (I J L M : Type) [Finite J] [Finite L]
    (A : Matrix K I J) (B : Matrix K J L) (C : Matrix K L M),
    product (product A B) C = product A (product B C)

/-- The identity matrix is neutral: `1 A = A` and `A 1 = A`. -/
noncomputable def IdentityNeutral : Prop :=
  ∀ (K : Type) [Field K] (I J : Type) [Finite I] [Finite J] (A : Matrix K I J),
    product (identity I) A = A ∧ product A (identity J) = A

/-- The transpose of a product: `(A B)ᵀ = Bᵀ Aᵀ`. -/
noncomputable def TransposeProduct : Prop :=
  ∀ (K : Type) [Field K] (I J L : Type) [Finite J] (A : Matrix K I J) (B : Matrix K J L),
    transpose (product A B) = product (transpose B) (transpose A)

/-- `A B` and `B A` have the same trace. -/
noncomputable def TraceProduct : Prop :=
  ∀ (K : Type) [Field K] (I J : Type) [Finite I] [Finite J]
    (A : Matrix K I J) (B : Matrix K J I),
    trace (product A B) = trace (product B A)

/-- An invertible matrix has exactly one inverse. -/
noncomputable def InverseExistsUnique : Prop :=
  ∀ (K : Type) [Field K] (I J : Type) [Finite I] [Finite J] (A : Matrix K I J), IsInvertible A → ∃! B, IsInverse A B

/-- An invertible matrix is square: if a matrix with rows indexed by `I` and columns indexed by `J` is invertible,
there is a bijection between `I` and `J`. -/
noncomputable def InvertibleSquare : Prop :=
  ∀ (K : Type) [Field K] (I J : Type) [Finite I] [Finite J] (A : Matrix K I J),
    IsInvertible A → ∃ e : I → J, Bijective e

end

/-- What this book claims and does not prove. It includes the claims of the book `Fields`, which it assumes. -/
class Claims : Prop extends fields : Fields.Claims where
  productAssociative : ProductAssociative
  identityNeutral : IdentityNeutral
  transposeProduct : TransposeProduct
  traceProduct : TraceProduct
  matrixInverseExistsUnique : InverseExistsUnique
  invertibleSquare : InvertibleSquare

/-! ## The inverse

From here on the claims of this book are assumed as well. -/

section

variable [claims : Claims] {K : Type} [Field K] {I J : Type} [Finite I] [Finite J]

/-- **The inverse** of an invertible matrix `A`: the `B` with `IsInverse A B`. It is formed from the fact `h` that
`A` is invertible. -/
noncomputable def inverse (A : Matrix K I J) (h : IsInvertible A) : Matrix K J I :=
  the (claims.matrixInverseExistsUnique K I J A h)

end

end TheoryLayer.LinearAlgebra
