import TheoryLayer.Books.UnitaryGroup

/-!
# Book: representations

This book builds on the earlier books and imports nothing else. **It assumes the claims of the book `UnitaryGroup`**
(and with them those of `LinearAlgebra` and `Topology`).

The book is about representations of a topological group `G` by complex matrices. All representations are
finite-dimensional and written in coordinates: a representation on `ℂᴶ`, for a finite set `J`, is a map from `G` to
the matrices indexed by `J`.

* **A representation** `ρ` of `G` on `ℂᴶ`: `ρ` maps the unit to the identity matrix and products to products, and it
  is continuous.
* **An invariant subspace**: a subspace of `ℂᴶ` which every `ρ g` maps into itself.
* **An irreducible representation**: `ℂᴶ` is not zero, and its only invariant subspaces are zero and the whole space.
* **An intertwiner** from `ρ` to `ρ'`: a matrix `A` with `A ρ(g) = ρ'(g) A` for all `g`. Two representations are
  isomorphic if there is an invertible intertwiner.
* **The character** of `ρ`: the function `g ↦ trace ρ(g)`.

The claims: isomorphic representations have the same character; and Schur's lemma, in two parts: an intertwiner
between irreducible representations is zero or invertible, and an intertwiner from an irreducible representation to
itself is a multiple of the identity matrix.
-/

namespace TheoryLayer.Representations

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Groups
open TheoryLayer.Topology
open TheoryLayer.UnitaryGroup

/-! **The assumption of this book**: the claims of the book `UnitaryGroup` hold. -/
section

variable [UnitaryGroup.Claims]

section

variable (N : NumberSystem) {G : Type} {J J' : Type} [Finite J] [Finite J']

/-! ## Representations -/

/-- **`ρ` is a representation** of the topological group `G` on `ℂᴶ`: it maps the unit to the identity matrix and
products to products, and it is continuous as a map into the space of complex matrices. -/
structure IsRepresentation [Group G] [TopologicalSpace G] (ρ : G → Matrix N.C J J) : Prop where
  map_one : ρ one = identity J
  map_mul : ∀ g h : G, ρ (g ∙ h) = product (ρ g) (ρ h)
  continuous :
    let _ := matrixSpace N J
    Continuous ρ

/-- The zero vector. -/
noncomputable def zero : Vec N.C J := fun _ => 0

/-- **`W` is an invariant subspace** of the representation `ρ`: it is a subspace of `ℂᴶ`, and every `ρ g` maps `W`
into itself. -/
noncomputable def IsInvariantSubspace (ρ : G → Matrix N.C J J) (W : Subset (Vec N.C J)) : Prop :=
  IsSubspace W ∧ ∀ g, IsInvariant (ρ g) W

/-- **`ρ` is irreducible**: `ℂᴶ` contains a non-zero vector, and every invariant subspace is zero or the whole of
`ℂᴶ`. -/
noncomputable def IsIrreducible (ρ : G → Matrix N.C J J) : Prop :=
  (∃ v : Vec N.C J, ¬ v = zero N) ∧
    ∀ W, IsInvariantSubspace N ρ W → (∀ v, v ∈ W → v = zero N) ∨ ∀ v, v ∈ W

/-- **`A` is an intertwiner** from `ρ` to `ρ'`: `A ρ(g) = ρ'(g) A` for all `g`. -/
noncomputable def IsIntertwiner (ρ : G → Matrix N.C J J) (ρ' : G → Matrix N.C J' J') (A : Matrix N.C J' J) : Prop :=
  ∀ g, product A (ρ g) = product (ρ' g) A

/-- **`ρ` and `ρ'` are isomorphic**: there is an invertible intertwiner from `ρ` to `ρ'`. -/
noncomputable def AreIsomorphic (ρ : G → Matrix N.C J J) (ρ' : G → Matrix N.C J' J') : Prop :=
  ∃ A, IsInvertible A ∧ IsIntertwiner N ρ ρ' A

/-- **The character** of `ρ`: the function `g ↦ trace ρ(g)`. -/
noncomputable def character (ρ : G → Matrix N.C J J) : G → N.C := fun g => trace (ρ g)

end

/-! ## Claims -/

/-- Isomorphic representations have the same character. -/
noncomputable def IsomorphicSameCharacter : Prop :=
  ∀ (N : NumberSystem) (G J J' : Type) [Finite J] [Finite J'] (ρ : G → Matrix N.C J J) (ρ' : G → Matrix N.C J' J'),
    AreIsomorphic N ρ ρ' → character N ρ = character N ρ'

/-- Schur's lemma, first part: an intertwiner between irreducible representations is zero or invertible. -/
noncomputable def SchurZeroOrInvertible : Prop :=
  ∀ (N : NumberSystem) (G J J' : Type) [Finite J] [Finite J'] (ρ : G → Matrix N.C J J) (ρ' : G → Matrix N.C J' J')
    (A : Matrix N.C J' J), IsIrreducible N ρ → IsIrreducible N ρ' → IsIntertwiner N ρ ρ' A →
    (A = fun _ _ => 0) ∨ IsInvertible A

/-- Schur's lemma, second part: an intertwiner from an irreducible representation to itself is a multiple of the
identity matrix. -/
noncomputable def SchurScalar : Prop :=
  ∀ (N : NumberSystem) (G J : Type) [Finite J] (ρ : G → Matrix N.C J J) (A : Matrix N.C J J),
    IsIrreducible N ρ → IsIntertwiner N ρ ρ A → ∃ c : N.C, A = fun i j => c * identity J i j

end

/-- What this book claims and does not prove. It includes the claims of the book `UnitaryGroup`, which it
assumes. -/
class Claims : Prop extends unitaryGroup : UnitaryGroup.Claims where
  isomorphicSameCharacter : IsomorphicSameCharacter
  schurZeroOrInvertible : SchurZeroOrInvertible
  schurScalar : SchurScalar

end TheoryLayer.Representations
