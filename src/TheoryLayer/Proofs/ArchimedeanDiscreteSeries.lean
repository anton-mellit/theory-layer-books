import Mathlib
import TheoryLayer.Drafts.ArchimedeanDiscreteSeries
import TheoryLayer.Proofs.DiscreteSeries
import TheoryLayer.Proofs.FunctionsOnPowers
import TheoryLayer.Proofs.ArchimedeanDiscreteSeries.Slices
import TheoryLayer.Proofs.ArchimedeanDiscreteSeries.Existence

/-!
# Proofs for the book `TheoryLayer.Drafts.ArchimedeanDiscreteSeries`

Untrusted proof code. The book assumes the first claims of the book `DiscreteSeries` and the claims of the book
`FunctionsOnPowers`; its claims include all the claims of `DiscreteSeries` and `FunctionsOnPowers`, which are provided
from their proofs.

* **Existence for the large gap** (`ArchimedeanDiscreteSeries/Existence.lean`): the product `∏_v f_v(g_v)_{x_v}` of
  non-zero solutions `f_v` at the places, given by the claim `ExistsForLargeGap` of the book `DiscreteSeries`.
* **The solutions form a vector space invariant under left translation** (`ArchimedeanDiscreteSeries/Slices.lean`):
  smoothness and square integrability on the power are preserved (`FunctionsOnPowers/Smooth.lean`,
  `FunctionsOnPowers/Square.lean`), and the slices of a sum, a multiple or a left translate are the sum, the multiple
  or a left translate of the slices, so their covariance and equations follow as in `DiscreteSeries/Solutions.lean`.
-/

namespace TheoryLayer.Proofs.ArchimedeanDiscreteSeries

open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.FunctionsOnPowers (lmulP)

/-- **The solutions on `U(p,q)^V` form a vector space.** -/
theorem archimedeanSolutionsSubspace [TheoryLayer.DiscreteSeries.Claims1] [TheoryLayer.FunctionsOnPowers.Claims] :
    TheoryLayer.ArchimedeanDiscreteSeries.ArchimedeanSolutionsSubspace := by
  intro N p q _ _ _ V _ hG hc hR a b JA JB _ _ A B
  refine ⟨isArchimedeanSolution_zero hG hc hR a b A B, fun f f' f'' hff h h' => ?_, fun c f f' hff h => ?_⟩
  · have e : f'' = fun g x => f g x + f' g x := funext fun g => funext fun x => hff g x
    subst e
    exact isArchimedeanSolution_add hG hc hR a b A B h h'
  · have e : f' = fun g x => c * f g x := funext fun g => funext fun x => hff g x
    subst e
    exact isArchimedeanSolution_smul hG hc hR a b A B c h

/-- **Left translates of solutions on `U(p,q)^V` are solutions.** -/
theorem archimedeanSolutionsLeftInvariant [TheoryLayer.DiscreteSeries.Claims1]
    [TheoryLayer.FunctionsOnPowers.Claims] :
    TheoryLayer.ArchimedeanDiscreteSeries.ArchimedeanSolutionsLeftInvariant := by
  intro N p q _ _ _ V _ hG hc hR a b JA JB _ _ A B h f f' hff hf
  have e : f' = fun g => f (lmulP hG h g) := funext fun g => hff g _ fun _ => rfl
  subst e
  exact isArchimedeanSolution_lmulP hG hc hR a b A B h hf

/-- **The claims of the book `TheoryLayer.Drafts.ArchimedeanDiscreteSeries`**, with the claims of the books
`DiscreteSeries` and `FunctionsOnPowers` from their proofs. -/
theorem claims : TheoryLayer.ArchimedeanDiscreteSeries.Claims :=
  haveI : TheoryLayer.DiscreteSeries.Claims := TheoryLayer.Proofs.DiscreteSeries.claims
  haveI : TheoryLayer.FunctionsOnPowers.Claims := TheoryLayer.Proofs.FunctionsOnPowers.claims
  { TheoryLayer.Proofs.DiscreteSeries.claims, TheoryLayer.Proofs.FunctionsOnPowers.claims with
    existsAtInfinityForLargeGap := existsAtInfinityForLargeGap
    archimedeanSolutionsSubspace := archimedeanSolutionsSubspace
    archimedeanSolutionsLeftInvariant := archimedeanSolutionsLeftInvariant }

end TheoryLayer.Proofs.ArchimedeanDiscreteSeries
