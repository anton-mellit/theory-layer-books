import Mathlib
import TheoryLayer.Books.Sets
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Spectrum

/-!
# Families of vectors as vectors indexed by pairs

Untrusted proof code. Mathlib, the definition of pairs of the book `Sets`, and `Pieri/Spectrum.lean`.

The tensor product `ℂᴶ ⊗ ℂ^ι` is used in two forms: as the families `w : ι → (J → ℂ)` (the form of the folder
`Pieri`, where matrices over `End(ℂᴶ)` act through `Pieri.act`), and as the vectors indexed by the pairs `(α, i)` of
the book (`Pair J ι → ℂ`), on which complex matrices indexed by pairs act.

* `unc`: the linear isomorphism `w ↦ ((α, i) ↦ (w i) α)`.
* `endFlat`: the isomorphism of algebras from the operators on families to the matrices indexed by pairs;
  `endFlat T (unc w) = unc (T w)` (`endFlat_mulVec`).
* `flat X = endFlat (act X)`: a matrix `X` over `End(ℂᴶ)`, indexed by `ι`, as a complex matrix indexed by pairs. Its
  entry at `((α, i), (α', i'))` is the entry `(α, α')` of the matrix of `X i i'` (`flat_apply`). `flat` respects sums,
  products, scalar multiples and `1`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open Matrix
open TheoryLayer.Sets (Pair)
open TheoryLayer.Proofs.DiscreteSeries.Pieri (act act_apply)

variable {ι J : Type}

/-- A family `w_i` of vectors of `ℂᴶ` as a vector indexed by pairs: `(unc w) (α, i) = (w i) α`. -/
def unc : (ι → J → ℂ) ≃ₗ[ℂ] (Pair J ι → ℂ) where
  toFun w := fun x => w x.snd x.fst
  invFun u := fun i α => u ⟨α, i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem unc_apply (w : ι → J → ℂ) (x : Pair J ι) : unc w x = w x.snd x.fst := rfl

@[simp] theorem unc_symm_apply (u : Pair J ι → ℂ) (i : ι) (α : J) : unc.symm u i α = u ⟨α, i⟩ := rfl

variable [Fintype (Pair J ι)] [DecidableEq (Pair J ι)]

/-- An operator on the families `ι → (J → ℂ)` as a matrix indexed by the pairs `(α, i)`. -/
def endFlat : Module.End ℂ (ι → J → ℂ) ≃ₐ[ℂ] Matrix (Pair J ι) (Pair J ι) ℂ :=
  ((unc (ι := ι) (J := J)).conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

theorem endFlat_mulVec (T : Module.End ℂ (ι → J → ℂ)) (u : Pair J ι → ℂ) :
    endFlat T *ᵥ u = unc (T (unc.symm u)) := by
  show LinearMap.toMatrix' ((unc (ι := ι) (J := J)).conjAlgEquiv ℂ T) *ᵥ u = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

/-- A matrix which acts on the vectors indexed by pairs as the operator `T` acts on families is `endFlat T`. -/
theorem eq_endFlat {D : Matrix (Pair J ι) (Pair J ι) ℂ} {T : Module.End ℂ (ι → J → ℂ)}
    (h : ∀ u, D *ᵥ u = unc (T (unc.symm u))) : D = endFlat T := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun u => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h, endFlat_mulVec]

variable [Fintype ι] [LinearOrder ι]

/-- A matrix over `End(ℂᴶ)` indexed by `ι`, as a complex matrix indexed by the pairs `(α, i)`. -/
def flat (X : Matrix ι ι (Module.End ℂ (J → ℂ))) : Matrix (Pair J ι) (Pair J ι) ℂ := endFlat (act X)

theorem flat_mulVec (X : Matrix ι ι (Module.End ℂ (J → ℂ))) (u : Pair J ι → ℂ) :
    flat X *ᵥ u = unc (act X (unc.symm u)) :=
  endFlat_mulVec _ _

theorem flat_mul (X Y : Matrix ι ι (Module.End ℂ (J → ℂ))) : flat (X * Y) = flat X * flat Y := by
  simp only [flat, map_mul]

theorem flat_one : flat (1 : Matrix ι ι (Module.End ℂ (J → ℂ))) = 1 := by
  simp only [flat, map_one]

theorem flat_zero : flat (0 : Matrix ι ι (Module.End ℂ (J → ℂ))) = 0 := by
  simp only [flat, map_zero]

theorem flat_add (X Y : Matrix ι ι (Module.End ℂ (J → ℂ))) : flat (X + Y) = flat X + flat Y := by
  simp only [flat, map_add]

theorem flat_smul (c : ℂ) (X : Matrix ι ι (Module.End ℂ (J → ℂ))) : flat (c • X) = c • flat X := by
  simp only [flat, map_smul]

theorem flat_sum {κ : Type} (s : Finset κ) (X : κ → Matrix ι ι (Module.End ℂ (J → ℂ))) :
    flat (∑ k ∈ s, X k) = ∑ k ∈ s, flat (X k) := by
  simp only [flat, map_sum]

/-- **The entries of `flat X`**: the entry at `((α, i), (α', i'))` is the entry `(α, α')` of the matrix of
`X i i'`. -/
theorem flat_apply [Fintype J] [DecidableEq J] (X : Matrix ι ι (Module.End ℂ (J → ℂ))) (x y : Pair J ι) :
    flat X x y = LinearMap.toMatrix' (X x.snd y.snd) x.fst y.fst := by
  have h1 : flat X x y = (flat X *ᵥ Pi.single y 1) x := by
    rw [Matrix.mulVec_single_one]
    rfl
  have h2 : ∀ j : ι, (unc.symm (Pi.single y (1 : ℂ)) : ι → J → ℂ) j =
      if j = y.snd then Pi.single y.fst 1 else 0 := by
    intro j
    funext α
    rw [unc_symm_apply]
    by_cases hj : j = y.snd
    · subst hj
      by_cases hα : α = y.fst
      · subst hα
        simp
      · have hne : (⟨α, y.snd⟩ : Pair J ι) ≠ y := fun h => hα (by rw [← h])
        simp [hne, hα]
    · have hne : (⟨α, j⟩ : Pair J ι) ≠ y := fun h => hj (by rw [← h])
      simp [hne, hj]
  rw [h1, flat_mulVec, unc_apply, act_apply, LinearMap.toMatrix'_apply]
  simp only [h2]
  rw [Finset.sum_eq_single y.snd]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
