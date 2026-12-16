import TheoryLayer.Books.Groups
import TheoryLayer.Books.Topology

/-!
# Book: topological groups

This book builds on the books `Sets`, `Groups` and `Topology` and imports
nothing else. **It assumes the claims of the book `Topology`** (for the topology of the pairs of elements of `G`).

* **A topological group** is a group with a topology for which the product `(g, h) ↦ g ∙ h` and the inverse
  `g ↦ g⁻¹` are continuous.
* **A continuous homomorphism** between topological groups.

The book has no claims.
-/

namespace TheoryLayer.TopologicalGroups

open TheoryLayer.Sets
open TheoryLayer.Groups
open TheoryLayer.Topology

/-! **The assumption of this book**: the claims of the book `Topology` hold. -/
variable [Topology.Claims]

section

variable (G : Type) [Group G] [TopologicalSpace G]

/-- The product `(g, h) ↦ g ∙ h`, as a map on the space of pairs, and the inverse `g ↦ g⁻¹` of `G` are
continuous. -/
noncomputable def IsTopologicalGroup : Prop :=
  (let _ := pairSpace G G
   Continuous fun p : Pair G G => p.fst ∙ p.snd) ∧ Continuous fun g : G => g⁻¹

/-- **A topological group**: a group with a topology which satisfies `IsTopologicalGroup`. One writes
`variable {G : Type} [Group G] [TopologicalSpace G] [TopologicalGroup G]`. -/
class TopologicalGroup : Prop where
  isTopologicalGroup : IsTopologicalGroup G

end

/-- **`f` is a continuous homomorphism** between topological groups. -/
noncomputable def IsContinuousHomomorphism {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (f : G → H) : Prop :=
  IsHomomorphism f ∧ Continuous f

end TheoryLayer.TopologicalGroups
