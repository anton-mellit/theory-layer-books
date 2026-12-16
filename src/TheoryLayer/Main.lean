import TheoryLayer.Library
import TheoryLayer.Proofs

/-- All claims of the library hold. The claims are stated in the books (`TheoryLayer/Books`) and collected in
`TheoryLayer/Library.lean`; this is the only place where the proofs are used. -/
theorem TheoryLayer.claims : TheoryLayer.Claims := TheoryLayer.Proofs.claims

/-- All examples of the library hold, for these claims. They are stated in `TheoryLayer/Examples` and collected in
`TheoryLayer/Library.lean`. -/
theorem TheoryLayer.examples : @TheoryLayer.Examples TheoryLayer.claims := TheoryLayer.Proofs.examples
