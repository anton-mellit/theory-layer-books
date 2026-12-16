import TheoryLayer.Proofs.DiscreteSeries.RealForm
import TheoryLayer.Proofs.FunctionsOnGroups
import TheoryLayer.Proofs.HighestWeight.Claims
import TheoryLayer.Proofs.DiscreteSeries.Solutions
import TheoryLayer.Proofs.DiscreteSeries.Kernel
import TheoryLayer.Proofs.DiscreteSeries.Rigidity
import TheoryLayer.Proofs.Sets

/-!
# Proofs for the book `TheoryLayer.Drafts.DiscreteSeries`

Untrusted proof code. The first claims: those of the books the book assumes, from their proofs, and the fact that
`U(p,q)` is a closed group of matrices and a real form (`DiscreteSeries/RealForm.lean`).

The book is a draft: its claims are not proved yet. The files in
`DiscreteSeries/` prove the claims of the previous version of the book, for the gaps `16 n²` and `2000 n³`: existence
(`Existence.lean`, which uses a claim that no longer exists), the kernel (`Kernel.lean`) and the reproducing formula
(`Rigidity`, from the Casimir lemma and the rigidity theorem of the compact edition). They are kept as material for the
new proofs.
-/

namespace TheoryLayer.Proofs.DiscreteSeries

/-- **The first claims of the book `TheoryLayer.Drafts.DiscreteSeries`.** -/
theorem claims1 : TheoryLayer.DiscreteSeries.Claims1 :=
  haveI : TheoryLayer.Sets.Claims := TheoryLayer.Proofs.Sets.claims
  haveI : TheoryLayer.FunctionsOnGroups.Claims := TheoryLayer.Proofs.FunctionsOnGroups.claims
  haveI : TheoryLayer.HighestWeight.Claims := TheoryLayer.Proofs.HighestWeight.claims
  { TheoryLayer.Proofs.Sets.claims, TheoryLayer.Proofs.FunctionsOnGroups.claims,
    TheoryLayer.Proofs.HighestWeight.claims with
    unitaryPQIsRealForm := unitaryPQIsRealForm }

end TheoryLayer.Proofs.DiscreteSeries
