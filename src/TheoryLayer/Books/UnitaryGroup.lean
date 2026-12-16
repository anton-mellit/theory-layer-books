import TheoryLayer.Books.LinearAlgebra
import TheoryLayer.Books.TopologicalGroups

/-!
# Book: the unitary group

This book builds on the earlier books and imports nothing else. **It assumes the claims of the books `LinearAlgebra`
and `Topology`.** It has two parts.

Here `I` is a finite set, and matrices are square complex matrices indexed by `I`, over the complex numbers of a
number system `N`. For `I = {1, …, n}` the groups below are `GL(n, ℂ)` and `U(n)`.

**Part 1: the unitary matrices.**

* The adjoint `A*` of a matrix: the conjugate transpose.
* The invertible matrices `GL(I)`, and the unitary matrices `U(I)`: the matrices `g` for which `g* g` is the identity
  matrix.
* The diagonal unitary matrices, the torus `T(I)`.

The first claims say that the invertible matrices, and the unitary matrices, form a group under the product of
matrices, in exactly one way each, and that every unitary matrix is invertible.

**Part 2: the unitary group.** Assuming the first claims, the book names two structures on the type `U N I` of
unitary matrices:

* `unitaryGroup N I`: *the* group structure whose product is the product of matrices;
* `unitarySpace N I`: the topology of `U(I)` as a subset of the space of complex matrices, which is the space of
  functions `I → I → ℂ`.

The further claims: with these, `U(I)` is a topological group; it is compact and Hausdorff; the torus `T(I)` of
diagonal unitary matrices is a subgroup.
-/

namespace TheoryLayer.UnitaryGroup

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Groups
open TheoryLayer.Topology
open TheoryLayer.TopologicalGroups

/-! # Part 1: the unitary matrices -/


/-! **The assumptions of this book**: the claims of the books `LinearAlgebra` and `Topology` hold. Part 1 uses only
those of `LinearAlgebra` (and with them those of `Fields`). -/
section

variable [fields : Fields.Claims]

/-- The complex numbers of a number system are a field. This states a fact about the operations which the complex
numbers already have; it chooses nothing. -/
noncomputable instance (N : NumberSystem) : Field N.C := ⟨fields.complexField N.R⟩

section

variable (N : NumberSystem) (I : Type) [Finite I]

variable {N} in
/-- The complex conjugate of `z = x + i y`: `x − i y`. -/
noncomputable def conj (z : N.C) : N.C := ⟨z.re, -z.im⟩

variable {N I} in
/-- **The adjoint** `A*` of a matrix `A`, the conjugate transpose: `A* i j = conj (A j i)`. -/
noncomputable def adjoint (A : Matrix N.C I I) : Matrix N.C I I := fun i j => conj (A j i)

/-- **The invertible matrices** `GL(I)`. -/
noncomputable def invertible : Subset (Matrix N.C I I) := fun g => IsInvertible g

/-- **The unitary matrices** `U(I)`: the matrices `g` for which `g* g` is the identity matrix. -/
noncomputable def unitary : Subset (Matrix N.C I I) := fun g => product (adjoint g) g = identity I

/-- **The torus** `T(I)`: the unitary matrices which are diagonal, that is, whose entries outside the diagonal are
`0`. -/
noncomputable def torus : Subset (Matrix N.C I I) := fun g => g ∈ unitary N I ∧ ∀ i j, ¬ i = j → g i j = 0

/-! ## The first claims -/

/-- **The invertible matrices form a group** under the product of matrices, in exactly one way: there is exactly one
group structure on `GL(I)` whose product is the product of matrices. -/
noncomputable def InvertibleGroupExistsUnique : Prop :=
  ∃! G : Group (Elem (invertible N I)), ∀ g h : Elem (invertible N I), (G.mul g h).val = product g.val h.val

/-- **The unitary matrices form a group** under the product of matrices, in exactly one way: there is exactly one
group structure on `U(I)` whose product is the product of matrices. -/
noncomputable def UnitaryGroupExistsUnique : Prop :=
  ∃! G : Group (Elem (unitary N I)), ∀ g h : Elem (unitary N I), (G.mul g h).val = product g.val h.val

/-- Every unitary matrix is invertible. -/
noncomputable def UnitaryInvertible : Prop := Included (unitary N I) (invertible N I)

end

end

/-- **The first claims of this book.** They include the claims of the book `LinearAlgebra`, which the book
assumes. -/
class Claims1 : Prop extends linearAlgebra : LinearAlgebra.Claims where
  invertibleGroupExistsUnique : ∀ (N : NumberSystem) (I : Type) [Finite I], InvertibleGroupExistsUnique N I
  unitaryGroupExistsUnique : ∀ (N : NumberSystem) (I : Type) [Finite I], UnitaryGroupExistsUnique N I
  unitaryInvertible : ∀ (N : NumberSystem) (I : Type) [Finite I], UnitaryInvertible N I

/-! # Part 2: the unitary group

From here on the first claims and the claims of the book `Topology` are assumed. -/

section

variable [claims1 : Claims1] [Topology.Claims]

section

variable (N : NumberSystem) (I : Type) [Finite I]

/-- **The unitary group** `U(I)`: the type of unitary matrices indexed by `I`. -/
noncomputable abbrev U : Type := Elem (unitary N I)

/-- **The group structure of `U(I)`**: the one whose product is the product of matrices. -/
noncomputable abbrev unitaryGroup : Group (U N I) := the (claims1.unitaryGroupExistsUnique N I)

/-- **The space of complex matrices** indexed by `I`: the functions `I → I → ℂ`, a product of copies of the complex
numbers. -/
noncomputable abbrev matrixSpace : TopologicalSpace (Matrix N.C I I) :=
  let _ := complexSpace N
  let _ := functionSpace I N.C
  functionSpace I (I → N.C)

/-- **The topology of `U(I)`**: that of a subset of the space of complex matrices. -/
noncomputable abbrev unitarySpace : TopologicalSpace (U N I) :=
  let _ := matrixSpace N I
  subsetSpace (unitary N I)

/-- The elements of `U(I)` which are diagonal matrices: the torus `T(I)`, as a subset of `U(I)`. -/
noncomputable def torusIn : Subset (U N I) := fun g => g.val ∈ torus N I

/-! ## Claims about the unitary group -/

/-- `U(I)` is a topological group: the product and the inverse are continuous. -/
noncomputable def UnitaryTopologicalGroup : Prop :=
  let _ := unitaryGroup N I
  let _ := unitarySpace N I
  IsTopologicalGroup (U N I)

/-- `U(I)` is compact. -/
noncomputable def UnitaryCompact : Prop :=
  let _ := unitarySpace N I
  IsCompact (U N I)

/-- `U(I)` is Hausdorff. -/
noncomputable def UnitaryHausdorff : Prop :=
  let _ := unitarySpace N I
  IsHausdorff (U N I)

/-- The torus `T(I)` is a subgroup of `U(I)`. -/
noncomputable def TorusSubgroup : Prop :=
  let _ := unitaryGroup N I
  IsSubgroup (torusIn N I)

end

end

/-- What this book claims and does not prove: the first claims, and the claims about the group `U(I)`. It includes
the claims of the book `Topology`, which Part 2 assumes. -/
class Claims : Prop extends unitaryGroup1 : Claims1, topology : Topology.Claims where
  unitaryTopologicalGroup : ∀ (N : NumberSystem) (I : Type) [Finite I], UnitaryTopologicalGroup N I
  unitaryCompact : ∀ (N : NumberSystem) (I : Type) [Finite I], UnitaryCompact N I
  unitaryHausdorff : ∀ (N : NumberSystem) (I : Type) [Finite I], UnitaryHausdorff N I
  torusSubgroup : ∀ (N : NumberSystem) (I : Type) [Finite I], TorusSubgroup N I

end TheoryLayer.UnitaryGroup
