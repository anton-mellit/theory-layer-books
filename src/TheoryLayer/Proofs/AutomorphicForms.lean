import Mathlib
import TheoryLayer.Drafts.AutomorphicForms
import TheoryLayer.Proofs.FiniteAdeles
import TheoryLayer.Proofs.ArchimedeanDiscreteSeries
import TheoryLayer.Proofs.AutomorphicForms.Frames
import TheoryLayer.Proofs.AutomorphicForms.Subspaces
import TheoryLayer.Proofs.AutomorphicForms.FiniteDimension
import TheoryLayer.Proofs.AutomorphicForms.Reduction

/-!
# Proofs for the book `TheoryLayer.Drafts.AutomorphicForms`

Untrusted proof code. The book assumes the claims of the books `FiniteAdeles` and `ArchimedeanDiscreteSeries`. The
claims of `ArchimedeanDiscreteSeries` are proved (`TheoryLayer.Proofs.ArchimedeanDiscreteSeries.claims`); those of
`FiniteAdeles` are proved from Borel's finiteness theorem (`TheoryLayer.Proofs.FiniteAdeles.claims_of`, with the
hypothesis `BorelFinitenessPrincipal`), so `claims_of` takes the same hypothesis.

* `TheoryLayer.Proofs.AutomorphicForms.Frames`: **frames exist** (an automorphism of `ℂ` extending each real place, by
  `RealPlaceExtends`, and the matrices of `IsEquivalentAtEveryPlace`); **archimedean images exist and are unique**,
  in the indefinite and the definite case: `x_τ = M_τ σ_τ(γ) M_τ⁻¹` lies in the group of `J`, since `σ_τ` is a ring
  isomorphism commuting with conjugation on `E`, so `σ(γ)* σ(H) σ(γ) = σ(H) = M* J M`.
* `TheoryLayer.Proofs.AutomorphicForms.Subspaces`: **the forms form vector spaces**: functions of archimedean type
  form a vector space (the slices of a sum or a multiple, as in `ArchimedeanDiscreteSeries/Slices.lean`), the level
  and automorphy conditions are linear, and `|z + w|² ≤ 2|z|² + 2|w|²`, `|c z|² = |c|² |z|²` for the bounds.
* `TheoryLayer.Proofs.AutomorphicForms.FiniteDimension`: **the algebraic forms of a given level are
  finite-dimensional**: a form vanishing at the finitely many representatives `r_d` of the double cosets
  (`DoubleCosetsFinite`) vanishes, so `f ↦ (f(r_d))_d` embeds the forms linearly into the finite-dimensional
  `D → ℂᵂ`; a basis of the forms is the finite spanning family.

* `TheoryLayer.Proofs.AutomorphicForms.Reduction`: **the reduction to arithmetic subgroups**
  (`FiniteDimensionReduction`): with the representatives `r_d` of the double cosets, an automorphic form `f` is
  determined by the functions `f(r_d)` (automorphy, level, and `z = ι(γ) (ι(γ)⁻¹ z)` in `U(p,q)^V`), each of which is
  a bounded function of archimedean type invariant under `Γ(r_d, K)`; so `f ↦ (f(r_d))_d` embeds the forms linearly
  into a product of finite-dimensional spaces, given by the hypothesis.

The finiteness of the real places, which the book uses for `V`, is the claim `RealPlacesFinite` of the book
`NumberFields` (`TheoryLayer.Proofs.NumberFields.realPlacesFinite`).
-/

namespace TheoryLayer.Proofs.AutomorphicForms

/-- **The assumptions of the book `TheoryLayer.Drafts.AutomorphicForms`**, from Borel's finiteness theorem for the
principal congruence subgroups: the claims of `FiniteAdeles` (from `BorelFinitenessPrincipal`) and of
`ArchimedeanDiscreteSeries` (proved). -/
theorem claims1_of (hB : @TheoryLayer.Proofs.FiniteAdeles.BorelFinitenessPrincipal
      TheoryLayer.Proofs.FiniteAdeles.claims2 TheoryLayer.Proofs.Rings.claims1) :
    TheoryLayer.AutomorphicForms.Claims1 :=
  { TheoryLayer.Proofs.FiniteAdeles.claims_of hB, TheoryLayer.Proofs.ArchimedeanDiscreteSeries.claims with }

/-- **The claims of the book `TheoryLayer.Drafts.AutomorphicForms`, from Borel's finiteness theorem** for the principal
congruence subgroups (`BorelFinitenessPrincipal`, the hypothesis of `TheoryLayer.Proofs.FiniteAdeles.claims_of`), with
the claims of the books `FiniteAdeles` and `ArchimedeanDiscreteSeries` from their proofs. No `sorry`. -/
theorem claims_of (hB : @TheoryLayer.Proofs.FiniteAdeles.BorelFinitenessPrincipal
      TheoryLayer.Proofs.FiniteAdeles.claims2 TheoryLayer.Proofs.Rings.claims1) :
    TheoryLayer.AutomorphicForms.Claims :=
  haveI : TheoryLayer.AutomorphicForms.Claims1 := claims1_of hB
  { automorphicForms1 := claims1_of hB
    archimedeanFrameExists := archimedeanFrameExists
    archimedeanImageExistsUnique := archimedeanImageExistsUnique
    definiteImageExistsUnique := definiteImageExistsUnique
    automorphicFormsSubspace := automorphicFormsSubspace
    algebraicFormsSubspace := algebraicFormsSubspace
    algebraicFormsFiniteDimensional := algebraicFormsFiniteDimensional
    finiteDimensionReduction := finiteDimensionReduction }

end TheoryLayer.Proofs.AutomorphicForms
