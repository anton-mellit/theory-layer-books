import TheoryLayer.Books.LinearAlgebra

/-!
# Book: determinants

This book builds on the book `LinearAlgebra` and imports nothing else. **It assumes the claims of the book
`LinearAlgebra`.**

Let `K` be a field and `I` a finite set.

* **A determinant** for the square matrices indexed by `I` is a function `d` of such matrices which is linear in each
  column, vanishes on every matrix with two equal columns, and takes the value `1` at the identity matrix.
* **Minors.** For a matrix `A` with rows indexed by `I` and columns indexed by `J`, and an injective map `ρ : J → I`,
  the minor of `A` at `ρ` is the determinant of the square matrix `(A (ρ b) b')`, indexed by `J`: the rows of `A` at
  `ρ(J)`, ordered by `ρ`.

The claim says that there is exactly one determinant; the book then defines `det` and the minors.
-/

namespace TheoryLayer.Determinants

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra

/-! **The assumption of this book**: the claims of the book `LinearAlgebra` hold. -/
section

variable [LinearAlgebra.Claims]

section

variable {K : Type} [Field K] {I : Type} [Finite I]

/-- The matrix `A` with its column `j` replaced by the vector `u`. -/
noncomputable def replaceColumn (A : Matrix K I I) (j : I) (u : Vec K I) : Matrix K I I :=
  fun a b => if b = j then u a else A a b

variable (K I) in
/-- **`d` is a determinant** for the square matrices indexed by `I`: it is linear in each column (replacing column `j`
by `u + c w` gives `d(… u …) + c d(… w …)`), it vanishes whenever two different columns are equal, and
`d(1) = 1`. -/
noncomputable def IsDeterminant (d : Matrix K I I → K) : Prop :=
  (∀ (A : Matrix K I I) (j : I) (u w : Vec K I) (c : K),
    d (replaceColumn A j (fun a => u a + c * w a)) = d (replaceColumn A j u) + c * d (replaceColumn A j w)) ∧
  (∀ (A : Matrix K I I) (j j' : I), ¬ j = j' → (∀ a, A a j = A a j') → d A = 0) ∧
  d (identity I) = 1

end

/-- There is exactly one determinant, for every field and every finite set of indices. -/
noncomputable def DeterminantExistsUnique : Prop :=
  ∀ (K : Type) [Field K] (I : Type) [Finite I], ∃! d, IsDeterminant K I d

end

/-- What this book claims and does not prove: the determinant exists and is unique. It includes the claims of the book
`LinearAlgebra`, which it assumes. -/
class Claims : Prop extends linearAlgebra : LinearAlgebra.Claims where
  determinantExistsUnique : DeterminantExistsUnique

/-! ## The determinant and the minors

From here on the claims of this book are assumed. -/

section

variable [c : Claims] {K : Type} [Field K] {I J : Type} [Finite I] [Finite J]

/-- **The determinant** `det A` of a square matrix. -/
noncomputable def det (A : Matrix K I I) : K := the (c.determinantExistsUnique K I) A

/-- **The minor** of the matrix `A` (rows `I`, columns `J`) at the injective map `ρ : J → I`: the determinant of the
square matrix `(A (ρ b) b')`. (The definition does not use injectivity; for a map which is not injective the minor
is `0`.) -/
noncomputable def minor (A : Matrix K I J) (ρ : J → I) : K := det (fun b b' => A (ρ b) b')

end

end TheoryLayer.Determinants
