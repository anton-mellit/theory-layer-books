import TheoryLayer.Proofs.HighestWeight.Classification

/-! Untrusted: the claims of the book `TheoryLayer.Books.HighestWeight`. -/

namespace TheoryLayer.Proofs.HighestWeight

/-- **The claims of the book `TheoryLayer.Books.HighestWeight`**, under its assumption (the claims of the book
`LieAlgebra`). -/
theorem claims : TheoryLayer.HighestWeight.Claims :=
  haveI : TheoryLayer.LieAlgebra.Claims := TheoryLayer.Proofs.LieAlgebra.claims
  { lieAlgebra := TheoryLayer.Proofs.LieAlgebra.claims
    powersExistUnique := powersExistUnique
    highestWeightExists := highestWeightExists
    highestWeightUnique := highestWeightUnique
    characterExistsUnique := characterExistsUnique
    irreducibleHasHighestWeight := irreducibleHasHighestWeight }

end TheoryLayer.Proofs.HighestWeight
