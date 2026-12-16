import Mathlib
import TheoryLayer.Drafts.AutomorphicForms
import TheoryLayer.Proofs.LinearAlgebra
import TheoryLayer.Proofs.UnitaryGroup1
import TheoryLayer.Proofs.AlgebraicNumbers
import TheoryLayer.Proofs.NumberFields

/-!
# Archimedean frames and archimedean images

Untrusted proof code, a helper of `TheoryLayer.Proofs.AutomorphicForms`.

* **Frames exist** (`archimedeanFrameExists`): at every real place `τ` choose an automorphism `σ_τ` of `ℂ` extending
  `τ` (`RealPlaceExtends`, for the number field `E⁺`) and a matrix `M_τ` with `σ_τ(H) = M_τ* J M_τ` (the hypothesis
  `IsEquivalentAtEveryPlace`).
* **Archimedean images** (`archimedeanImageExistsUnique`, `definiteImageExistsUnique`): `x_τ = M_τ σ_τ(γ) M_τ⁻¹`.
  An automorphism `σ` of `ℂ` is a ring isomorphism, so `σ(A B) = σ(A) σ(B)` (`entrywise_product`), and on a CM field
  it commutes with conjugation, so `σ(γ*) = σ(γ)*` for `γ` with entries in `E` (`entrywise_adjoint`). Hence
  `σ(γ)* σ(H) σ(γ) = σ(γ* H γ) = σ(H)`, and with `σ(H) = M* J M`:
  `x* J x = M⁻* σ(γ)* M* J M σ(γ) M⁻¹ = M⁻* σ(H) M⁻¹ = M⁻* M* J M M⁻¹ = J` (`image_mem`). Uniqueness: `x M = x' M`
  with `M` invertible gives `x = x'`.
-/

namespace TheoryLayer.Proofs.AutomorphicForms

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product IsInverse IsInvertible)
open TheoryLayer.UnitaryGroup (conj adjoint unitary)
open TheoryLayer.AlgebraicNumbers (IsAutomorphism)
open TheoryLayer.NumberFields (CMField IsCMField IsNumberField fixedField)
open TheoryLayer.FiniteAdeles (IsMatrixOver unitaryGroupOver)
open TheoryLayer.DiscreteSeries (signMatrix unitaryPQ)
open TheoryLayer.AutomorphicForms (entrywise InfinitePlace IsArchimedeanFrame IsArchimedeanImage
  IsEquivalentAtEveryPlace)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup1 (adjoint_product adjoint_identity of_product)
open TheoryLayer.Proofs.AlgebraicNumbers (automorphismRingEquiv)

set_option linter.unusedSectionVars false

section Frames

variable [TheoryLayer.AutomorphicForms.Claims1]

/-! ## Frames -/

/-- **Archimedean frames exist** when `H` is equivalent to `J` at every real place. -/
theorem archimedeanFrameExists : TheoryLayer.AutomorphicForms.ArchimedeanFrameExists := by
  intro N E _ I _ H J hHJ
  have hE : IsCMField N E := CMField.isCMField
  have hF : IsNumberField N (fixedField N E) :=
    (TheoryLayer.Proofs.NumberFields.fixedFieldTotallyReal N E hE).1.1
  have hext : ∀ τ : InfinitePlace N E, ∃ s, IsAutomorphism N s ∧
      ∀ z : Elem (fixedField N E), s z.val = TheoryLayer.Numbers.Complex.ofReal (τ.val z) :=
    fun τ => TheoryLayer.Proofs.NumberFields.realPlaceExtends N (fixedField N E) τ.val hF τ.mem
  choose σ hσ hσz using hext
  have hM : ∀ τ, ∃ M, IsInvertible M ∧ entrywise (σ τ) H = product (adjoint M) (product J M) :=
    fun τ => hHJ (σ τ) (hσ τ)
  choose M hM1 hM2 using hM
  exact ⟨σ, M, ⟨hσ, hσz, hM1, hM2⟩⟩

/-! ## `σ` applied entry by entry -/

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I]

/-- An automorphism of `ℂ`, applied entry by entry, maps products to products. -/
theorem entrywise_product {σ : N.C → N.C} (hσ : IsAutomorphism N σ) (A B : I → I → N.C) :
    entrywise σ (product A B) = product (entrywise σ A) (entrywise σ B) := by
  have := finite_of_finite I
  let _ := Fintype.ofFinite I
  funext i j
  show σ (product A B i j) = product (entrywise σ A) (entrywise σ B) i j
  rw [product_apply, product_apply]
  show automorphismRingEquiv hσ (∑ k, A i k * B k j) = ∑ k, σ (A i k) * σ (B k j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rfl

/-- On a matrix with entries in a CM field, an automorphism of `ℂ` commutes with the adjoint. -/
theorem entrywise_adjoint {E : Subset N.C} (hE : IsCMField N E) {σ : N.C → N.C} (hσ : IsAutomorphism N σ)
    (A : I → I → N.C) (hA : IsMatrixOver N E A) :
    entrywise σ (adjoint A) = adjoint (entrywise σ A) := by
  funext i j
  exact hE.conj_comm σ hσ (A j i) (hA j i)

/-- `Matrix.of` of the book's identity matrix is Mathlib's `1`. -/
theorem of_identity [Fintype I] [DecidableEq I] : Matrix.of (identity I : I → I → N.C) = 1 := by
  rw [identity_eq_one]
  rfl

/-- **The image is in the group of `J`**: for `σ(H) = M* J M`, `M` invertible with inverse `Mi` and a rational point
`γ`, the matrix `x = M σ(γ) Mi` satisfies `x* J x = J`. -/
theorem image_mem {E : Subset N.C} (hE : IsCMField N E) {σ : N.C → N.C} (hσ : IsAutomorphism N σ)
    {H J M Mi : I → I → N.C} (hMi : IsInverse M Mi)
    (hHM : entrywise σ H = product (adjoint M) (product J M)) {γ : I → I → N.C}
    (hγ : unitaryGroupOver N E H γ) :
    product (adjoint (product M (product (entrywise σ γ) Mi)))
      (product J (product M (product (entrywise σ γ) Mi))) = J := by
  classical
  have := finite_of_finite I
  let _ := Fintype.ofFinite I
  have h1 : product (adjoint (entrywise σ γ)) (product (entrywise σ H) (entrywise σ γ)) = entrywise σ H := by
    have h := congrArg (entrywise σ) hγ.2.2
    rwa [entrywise_product hσ, entrywise_product hσ, entrywise_adjoint hE hσ γ hγ.1] at h
  have h2 : product (adjoint Mi) (adjoint M) = identity I := by
    rw [← adjoint_product, hMi.1, adjoint_identity]
  have h3 : product M Mi = identity I := hMi.1
  rw [adjoint_product, adjoint_product]
  apply Matrix.of.injective
  replace h1 := congrArg Matrix.of h1
  replace h2 := congrArg Matrix.of h2
  replace h3 := congrArg Matrix.of h3
  replace hHM := congrArg Matrix.of hHM
  simp only [of_product, of_identity] at h1 h2 h3 hHM ⊢
  generalize Matrix.of (entrywise σ H) = SH at h1 hHM
  generalize Matrix.of (entrywise σ γ) = S at h1 ⊢
  generalize Matrix.of (adjoint (entrywise σ γ)) = S' at h1 ⊢
  generalize Matrix.of (adjoint M) = M' at h2 hHM ⊢
  generalize Matrix.of (adjoint Mi) = Mi' at h2 ⊢
  generalize Matrix.of M = m at h3 hHM ⊢
  generalize Matrix.of Mi = mi at h3 ⊢
  generalize Matrix.of J = j at hHM ⊢
  subst hHM
  calc Mi' * S' * M' * (j * (m * (S * mi)))
      = Mi' * ((S' * (M' * (j * m) * S)) * mi) := by simp only [Matrix.mul_assoc]
    _ = Mi' * (M' * (j * m) * mi) := by rw [h1]
    _ = (Mi' * M') * j * (m * mi) := by simp only [Matrix.mul_assoc]
    _ = j := by rw [h2, h3, Matrix.one_mul, Matrix.mul_one]

/-- The image `x = M σ(γ) Mi` satisfies `x M = M σ(γ)`. -/
theorem image_rel {M Mi S : I → I → N.C} (hMi : IsInverse M Mi) :
    product (product M (product S Mi)) M = product M S := by
  classical
  have := finite_of_finite I
  let _ := Fintype.ofFinite I
  have h4 := congrArg Matrix.of hMi.2
  apply Matrix.of.injective
  simp only [of_product, of_identity] at h4 ⊢
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h4, Matrix.mul_one]

/-- **The image is unique**: `x M = M S` and `x' M = M S` with `M` invertible give `x = x'`. -/
theorem image_unique {M Mi S x x' : I → I → N.C} (hMi : IsInverse M Mi) (hx : product x M = product M S)
    (hx' : product x' M = product M S) : x = x' := by
  classical
  have := finite_of_finite I
  let _ := Fintype.ofFinite I
  have h3 := congrArg Matrix.of hMi.1
  replace hx := congrArg Matrix.of hx
  replace hx' := congrArg Matrix.of hx'
  simp only [of_product, of_identity] at h3 hx hx'
  apply Matrix.of.injective
  calc Matrix.of x = Matrix.of x * (Matrix.of M * Matrix.of Mi) := by rw [h3, Matrix.mul_one]
    _ = (Matrix.of x * Matrix.of M) * Matrix.of Mi := (Matrix.mul_assoc _ _ _).symm
    _ = (Matrix.of x' * Matrix.of M) * Matrix.of Mi := by rw [hx, hx']
    _ = Matrix.of x' * (Matrix.of M * Matrix.of Mi) := Matrix.mul_assoc _ _ _
    _ = Matrix.of x' := by rw [h3, Matrix.mul_one]

end Frames

/-! ## Archimedean images -/

section Images

variable [TheoryLayer.AutomorphicForms.Claims1]

/-- **The archimedean image exists and is unique**, for a frame with model `J` and a group `G` of matrices containing
every `x` with `x* J x = J`. -/
theorem imageExistsUnique {N : NumberSystem} {E : Subset N.C} [CMField N E] {I : Type} [TheoryLayer.Sets.Finite I]
    {H J : I → I → N.C} {σ : InfinitePlace N E → N.C → N.C} {M : InfinitePlace N E → I → I → N.C}
    (hF : IsArchimedeanFrame H J σ M) {G : Subset (I → I → N.C)}
    (hG : ∀ x, product (adjoint x) (product J x) = J → G x) {γ : I → I → N.C}
    (hγ : unitaryGroupOver N E H γ) :
    ∃! x : TheoryLayer.FunctionsOnPowers.Power (InfinitePlace N E) G, IsArchimedeanImage σ M γ x := by
  have hE : IsCMField N E := CMField.isCMField
  have hinv : ∀ τ, ∃ Mi, IsInverse (M τ) Mi := hF.invertible
  choose Mi hMi using hinv
  refine ⟨fun τ => ⟨product (M τ) (product (entrywise (σ τ) γ) (Mi τ)),
    hG _ (image_mem hE (hF.isAutomorphism τ) (hMi τ) (hF.equivalence τ) hγ)⟩,
    fun τ => image_rel (hMi τ), fun y hy => funext fun τ => Elem.ext' ?_⟩
  exact image_unique (hMi τ) (hy τ) (image_rel (hMi τ))

/-- **The archimedean image exists and is unique**, in the indefinite case. -/
theorem archimedeanImageExistsUnique : TheoryLayer.AutomorphicForms.ArchimedeanImageExistsUnique := by
  intro N E _ p q _ H σ M hF γ hγ
  exact imageExistsUnique hF (fun x hx => hx) hγ

/-- **The archimedean image exists and is unique**, in the definite case. -/
theorem definiteImageExistsUnique : TheoryLayer.AutomorphicForms.DefiniteImageExistsUnique := by
  intro N E _ I _ H σ M hF γ hγ
  refine imageExistsUnique hF (fun x hx => ?_) hγ
  show product (adjoint x) x = identity I
  rw [(identityNeutral N.C I I x).1] at hx
  exact hx

end Images

end TheoryLayer.Proofs.AutomorphicForms
