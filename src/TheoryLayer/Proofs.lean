import TheoryLayer.Library
import TheoryLayer.Proofs.Numbers
import TheoryLayer.Proofs.Sets
import TheoryLayer.Proofs.Fields
import TheoryLayer.Proofs.LinearAlgebra
import TheoryLayer.Proofs.Topology1
import TheoryLayer.Proofs.Topology2
import TheoryLayer.Proofs.Calculus
import TheoryLayer.Proofs.Manifolds1
import TheoryLayer.Proofs.Manifolds2
import TheoryLayer.Proofs.Groups
import TheoryLayer.Proofs.UnitaryGroup1
import TheoryLayer.Proofs.UnitaryGroup2
import TheoryLayer.Proofs.Representations
import TheoryLayer.Proofs.LieAlgebra
import TheoryLayer.Proofs.HighestWeight.Claims
import TheoryLayer.Proofs.DiscreteSeries
import TheoryLayer.Proofs.FunctionsOnPowers
import TheoryLayer.Proofs.AlgebraicNumbers
import TheoryLayer.Proofs.Determinants
import TheoryLayer.Proofs.Series
import TheoryLayer.Proofs.Rings
import TheoryLayer.Proofs.NumberFields
import TheoryLayer.Proofs.Examples.HighestWeight
import TheoryLayer.Proofs.Examples.BoundedSupport
import TheoryLayer.Proofs.Examples.DiscreteSeries

/-! Untrusted: all claims of the library, assembled from the proofs of each book. -/

theorem TheoryLayer.Proofs.claims : TheoryLayer.Claims :=
  { TheoryLayer.Proofs.Numbers.claims, TheoryLayer.Proofs.Groups.claims, TheoryLayer.Proofs.Manifolds2.claims,
    TheoryLayer.Proofs.DiscreteSeries.claims1, TheoryLayer.Proofs.FunctionsOnPowers.claims,
    TheoryLayer.Proofs.AlgebraicNumbers.claims,
    TheoryLayer.Proofs.Determinants.claims, TheoryLayer.Proofs.NumberFields.claims,
    TheoryLayer.Proofs.Rings.claims with }

/-- Untrusted: all examples of the library, for the claims above. -/
theorem TheoryLayer.Proofs.examples : @TheoryLayer.Examples TheoryLayer.Proofs.claims :=
  haveI : TheoryLayer.Claims := TheoryLayer.Proofs.claims
  { highestWeight := TheoryLayer.Proofs.Examples.HighestWeight.examples
    discreteSeries := TheoryLayer.Proofs.Examples.DiscreteSeries.examples }
