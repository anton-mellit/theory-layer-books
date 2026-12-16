import TheoryLayer.Books.Logic
import TheoryLayer.Books.Numbers
import TheoryLayer.Books.Sets
import TheoryLayer.Books.Fields
import TheoryLayer.Books.LinearAlgebra
import TheoryLayer.Books.Topology
import TheoryLayer.Books.Calculus
import TheoryLayer.Books.Manifolds
import TheoryLayer.Books.Groups
import TheoryLayer.Books.TopologicalGroups
import TheoryLayer.Books.UnitaryGroup
import TheoryLayer.Books.Representations
import TheoryLayer.Books.LieAlgebra
import TheoryLayer.Books.HighestWeight
import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Drafts.DiscreteSeries
import TheoryLayer.Books.FunctionsOnPowers
import TheoryLayer.Books.ExpLog
import TheoryLayer.Books.Arithmetic
import TheoryLayer.Books.AlgebraicNumbers
import TheoryLayer.Books.Determinants
import TheoryLayer.Books.Series
import TheoryLayer.Books.Rings
import TheoryLayer.Books.NumberFields
import TheoryLayer.Examples.HighestWeight
import TheoryLayer.Examples.DiscreteSeries

/-! # The library: all books and all their claims

The claims of a book include the claims of the books it assumes:

* those of `Manifolds` include those of `Calculus`, which include those of `Fields`, `Topology` and `ExpLog`;
* those of `NumberFields` include those of `AlgebraicNumbers`;
* those of `AlgebraicNumbers` include those of `Fields` and `Arithmetic`, which include those of `Sets` and `ExpLog`;
* those of `Determinants` include those of `LinearAlgebra`;
* the first claims of `DiscreteSeries` include those of `Sets`, `FunctionsOnGroups` and `HighestWeight`;
* those of `FunctionsOnPowers` include those of `FunctionsOnGroups`, which include those of `LieAlgebra` and
  `Calculus`;
* those of `HighestWeight` include those of `LieAlgebra`, which include those of `Representations`, which include
  those of `UnitaryGroup`, which include those of `LinearAlgebra` and `Topology`.

So the list below names each book once, directly or through a later book. The books `Logic`, `TopologicalGroups`
and `Series` have no claims.

**Drafts** (in `TheoryLayer/Drafts`), not in the catalogue because their claims are not proved yet: `DiscreteSeries`
(only its first claims are listed), `ArchimedeanDiscreteSeries`, `FiniteAdeles` and `AutomorphicForms`. -/

namespace TheoryLayer

/-- All claims of the library. -/
class Claims : Prop extends
  numbers : Numbers.Claims,
  groups : Groups.Claims,
  manifolds : Manifolds.Claims,
  discreteSeries1 : DiscreteSeries.Claims1,
  functionsOnPowers : FunctionsOnPowers.Claims,
  algebraicNumbers : AlgebraicNumbers.Claims,
  determinants : Determinants.Claims,
  numberFields : NumberFields.Claims,
  rings : Rings.Claims

/-- All examples of the library (`TheoryLayer/Examples`), for the claims above: one field per example file. They
test the books; nothing depends on them. -/
structure Examples [Claims] : Prop where
  highestWeight : HighestWeight.Examples
  discreteSeries : DiscreteSeries.Examples

end TheoryLayer
