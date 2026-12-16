import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Infinitesimal
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Separation
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Projectors
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Flat

/-!
# The representations `π ⊗ V` and `π ⊗ V*` of the unitary group

Untrusted proof code. Mathlib, with the tensor product of matrices indexed by the book's pairs (`kronC` of
`Glue.lean`). Let `π` be a continuous representation of the unitary matrices indexed by `ι` on `ℂᴶ` (`IsContRep`),
`dπ` its complexified derivative (`dC π`), and `genOf π a b = dπ(E_ab)`.

* `tensRep π g = π(g) ⊗ g` and `tensRepDual π g = π(g) ⊗ conj(g)` are continuous representations on the vectors
  indexed by the pairs `(α, i)` (`isContRep_tensRep`, `isContRep_tensRepDual`). These are `π ⊗ V` and `π ⊗ V*`, for
  the standard representation `V = ℂ^ι`.
* Their derivatives (`dC_tensRep`, `dC_tensRepDual`): `dπ(Z) ⊗ 1 + 1 ⊗ Z` and `dπ(Z) ⊗ 1 − 1 ⊗ Zᵀ`, by the product
  rule for `t ↦ π(exp(t X)) ⊗ exp(t X)`. For `Z = E_ab` these are the gl-families `tensorV (genOf π)` and
  `tensorVdual (genOf π)` of `Pieri/Spectrum.lean`, in the coordinates of `Flat.lean` (`dC_tensRep_single`,
  `dC_tensRepDual_single`).
* Hence a matrix over `End(ℂᴶ)` which commutes with the gl-family commutes with the group: this holds for `𝔸ᵀ` on
  `π ⊗ V` and for `𝔸` on `π ⊗ V*` (`flat_transpose_comm_group`, `flat_of_comm_group`), and for the projectors
  `flat (plusProj (genOf π) a i)` and `flat (minusProj (genOf π) a i)` (`flat_plusProj_comm_group`,
  `flat_minusProj_comm_group`).
* An invariant positive definite form `G` of `π` gives the invariant positive definite form `G ⊗ 1` of both
  (`gram_tensRep`, `gram_tensRepDual`, `posDef_kronC_one`).
* If `(ℂᴶ, genOf π)` is a unitary highest weight module of weight `a`, a highest weight vector of `π ⊗ V` fixed by the
  projector of the row `i` has weight `a + e_i` (`weight_of_fixed_plus`, from `hw_tensorV`: its weight is `a + e_k` and
  `act 𝔸ᵀ` multiplies it by `l_k + 1`, and the numbers `l_k` are pairwise different); for `π ⊗ V*` the weight is
  `a − e_i` (`weight_of_fixed_minus`).
* **Separation** (`exists_intertwiner_plus`, `exists_intertwiner_minus`): if `π_C` is irreducible with a highest
  weight vector of weight `a + e_i`, then for every `x ≠ 0` fixed by the projector of the row `i` there is a matrix
  `φ` with `φ (π(g) ⊗ g) = π_C(g) φ` for all unitary `g` and `φ x ≠ 0`; the same for `π ⊗ V*` and `a − e_i`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open TheoryLayer.Sets (Pair)
open TheoryLayer.Proofs.LieAlgebra (IsContRep unitarySet IsSkew dRep dC rePart imPart isSkew_rePart isSkew_imPart
  rePart_add_imPart expCurve expCurve_zero hasDerivAt_expCurve_zero hasDerivAt_dRep hasDerivAt_matrix_iff)
open TheoryLayer.Proofs.DiscreteSeries.Glue (kronC kronC_eq kronC_mul kronC_one)
open TheoryLayer.Proofs.DiscreteSeries.Infinitesimal (kronC_add_left kronC_add_right kronC_smul_left kronC_smul_right
  kronC_one_right_mulVec kronC_one_left_mulVec)
open TheoryLayer.Proofs.DiscreteSeries.Pieri
open Matrix
open scoped Matrix.Norms.Operator ComplexOrder

/- In this file the equality of a linearly ordered index set is decided as in the folder `Pieri`. -/
attribute [local instance 200] LinearOrder.toDecidableEq

/-! ## Tensor products of matrices -/

section Kron

variable {A A' B B' : Type}

theorem kronC_conjTranspose (M : Matrix A A' ℂ) (M' : Matrix B B' ℂ) : (kronC M M')ᴴ = kronC Mᴴ M'ᴴ := by
  ext x y
  simp [kronC, conjTranspose_apply]

theorem kronC_neg_right (M : Matrix A A' ℂ) (L : Matrix B B' ℂ) : kronC M (-L) = -kronC M L := by
  ext x y
  simp [kronC]

variable [Fintype A] [Fintype B] [DecidableEq B]

/-- A positive definite form `G` on `ℂᴬ` gives the positive definite form `G ⊗ 1` on the vectors indexed by pairs. -/
theorem posDef_kronC_one {G : Matrix A A ℂ} (hG : G.PosDef) : (kronC G (1 : Matrix B B ℂ)).PosDef := by
  rw [kronC_eq]
  exact (hG.kronecker PosDef.one).submatrix (TheoryLayer.Proofs.Sets.pairEquiv A B).injective

end Kron

/-! ## The two representations -/

section Rep

variable {ι J : Type} [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J] [Fintype (Pair J ι)]
  [DecidableEq (Pair J ι)] {π : Matrix ι ι ℂ → Matrix J J ℂ}

/-- The representation `π ⊗ V`: `g ↦ π(g) ⊗ g`. -/
def tensRep (π : Matrix ι ι ℂ → Matrix J J ℂ) (g : Matrix ι ι ℂ) : Matrix (Pair J ι) (Pair J ι) ℂ :=
  kronC (π g) g

/-- The representation `π ⊗ V*`: `g ↦ π(g) ⊗ conj(g)`. -/
def tensRepDual (π : Matrix ι ι ℂ → Matrix J J ℂ) (g : Matrix ι ι ℂ) : Matrix (Pair J ι) (Pair J ι) ℂ :=
  kronC (π g) (g.map (starRingEnd ℂ))

/-- **`π ⊗ V` is a continuous representation of the unitary group.** -/
theorem isContRep_tensRep (hπ : IsContRep π) : IsContRep (tensRep π) where
  map_one := by rw [tensRep, hπ.map_one, kronC_one]
  map_mul := fun g hg h hh => by rw [tensRep, tensRep, tensRep, hπ.map_mul g hg h hh, kronC_mul]
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun x y => ?_
    have h1 : Continuous fun g : unitarySet ι => π g.1 x.fst y.fst :=
      (continuousOn_iff_continuous_domRestrict.1 hπ.continuousOn).matrix_elem _ _
    have h2 : Continuous fun g : unitarySet ι => g.1 x.snd y.snd := continuous_subtype_val.matrix_elem _ _
    exact h1.mul h2

/-- **`π ⊗ V*` is a continuous representation of the unitary group.** -/
theorem isContRep_tensRepDual (hπ : IsContRep π) : IsContRep (tensRepDual π) where
  map_one := by rw [tensRepDual, hπ.map_one, Matrix.map_one _ (map_zero _) (map_one _), kronC_one]
  map_mul := fun g hg h hh => by
    rw [tensRepDual, tensRepDual, tensRepDual, hπ.map_mul g hg h hh, Matrix.map_mul, kronC_mul]
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun x y => ?_
    have h1 : Continuous fun g : unitarySet ι => π g.1 x.fst y.fst :=
      (continuousOn_iff_continuous_domRestrict.1 hπ.continuousOn).matrix_elem _ _
    have h2 : Continuous fun g : unitarySet ι => starRingEnd ℂ (g.1 x.snd y.snd) :=
      Complex.continuous_conj.comp (continuous_subtype_val.matrix_elem _ _)
    exact h1.mul h2

omit [DecidableEq (Pair J ι)] in
/-- The derivative of `π ⊗ V` in a skew-Hermitian direction: `dπ(X) ⊗ 1 + 1 ⊗ X`. -/
theorem dRep_tensRep (hπ : IsContRep π) {X : Matrix ι ι ℂ} (hX : IsSkew X) :
    dRep (tensRep π) X = kronC (dRep π X) 1 + kronC 1 X := by
  have h1 := hasDerivAt_dRep hπ hX
  have h2 := hasDerivAt_expCurve_zero X
  have key : HasDerivAt (fun t => tensRep π (expCurve X t)) (kronC (dRep π X) 1 + kronC 1 X) 0 := by
    refine (hasDerivAt_matrix_iff _ _ _).2 (hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y => ?_)
    have e1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 ((hasDerivAt_matrix_iff _ _ _).1 h1) x.fst) y.fst
    have e2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 ((hasDerivAt_matrix_iff _ _ _).1 h2) x.snd) y.snd
    have e3 := e1.mul e2
    simp only [expCurve_zero, hπ.map_one] at e3
    exact e3
  exact key.deriv

omit [DecidableEq (Pair J ι)] in
/-- The derivative of `π ⊗ V*` in a skew-Hermitian direction: `dπ(X) ⊗ 1 + 1 ⊗ conj(X)`. -/
theorem dRep_tensRepDual (hπ : IsContRep π) {X : Matrix ι ι ℂ} (hX : IsSkew X) :
    dRep (tensRepDual π) X = kronC (dRep π X) 1 + kronC 1 (X.map (starRingEnd ℂ)) := by
  have h1 := hasDerivAt_dRep hπ hX
  have h2 := hasDerivAt_expCurve_zero X
  have key : HasDerivAt (fun t => tensRepDual π (expCurve X t))
      (kronC (dRep π X) 1 + kronC 1 (X.map (starRingEnd ℂ))) 0 := by
    refine (hasDerivAt_matrix_iff _ _ _).2 (hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y => ?_)
    have e1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 ((hasDerivAt_matrix_iff _ _ _).1 h1) x.fst) y.fst
    have e2 := (hasDerivAt_pi.1 (hasDerivAt_pi.1 ((hasDerivAt_matrix_iff _ _ _).1 h2) x.snd) y.snd).star
    have e3 := e1.mul e2
    simp only [expCurve_zero, hπ.map_one] at e3
    convert e3 using 1
    · rfl
    · simp only [Matrix.add_apply, kronC, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
  exact key.deriv

omit [Fintype ι] [LinearOrder ι] in
/-- For a skew-Hermitian matrix, `conj(X) = −Xᵀ`. -/
theorem map_conj_of_isSkew {X : Matrix ι ι ℂ} (hX : IsSkew X) : X.map (starRingEnd ℂ) = -Xᵀ := by
  ext a b
  have h := congrFun (congrFun hX b) a
  simpa [Matrix.star_apply] using h

/-- **The derivative of `π ⊗ V`**: `dπ(Z) ⊗ 1 + 1 ⊗ Z`. -/
theorem dC_tensRep (hπ : IsContRep π) (Z : Matrix ι ι ℂ) :
    dC (tensRep π) Z = kronC (dC π Z) 1 + kronC 1 Z := by
  have hZ : kronC (1 : Matrix J J ℂ) Z = kronC 1 (rePart Z) + Complex.I • kronC 1 (imPart Z) := by
    rw [← kronC_smul_right, ← kronC_add_right, rePart_add_imPart]
  rw [hZ]
  unfold dC
  rw [dRep_tensRep hπ (isSkew_rePart Z), dRep_tensRep hπ (isSkew_imPart Z), kronC_add_left, kronC_smul_left]
  module

/-- **The derivative of `π ⊗ V*`**: `dπ(Z) ⊗ 1 − 1 ⊗ Zᵀ`. -/
theorem dC_tensRepDual (hπ : IsContRep π) (Z : Matrix ι ι ℂ) :
    dC (tensRepDual π) Z = kronC (dC π Z) 1 - kronC 1 Zᵀ := by
  have hZ : kronC (1 : Matrix J J ℂ) Zᵀ = kronC 1 (rePart Z)ᵀ + Complex.I • kronC 1 (imPart Z)ᵀ := by
    rw [← kronC_smul_right, ← kronC_add_right, ← Matrix.transpose_smul, ← Matrix.transpose_add,
      rePart_add_imPart]
  rw [hZ]
  unfold dC
  rw [dRep_tensRepDual hπ (isSkew_rePart Z), dRep_tensRepDual hπ (isSkew_imPart Z),
    map_conj_of_isSkew (isSkew_rePart Z), map_conj_of_isSkew (isSkew_imPart Z), kronC_neg_right, kronC_neg_right,
    kronC_add_left, kronC_smul_left]
  module

/-- `dπ(E_ab) ⊗ 1 + 1 ⊗ E_ab` on the vectors indexed by pairs is `tensorV (genOf π) a b` on families. -/
theorem dC_tensRep_single_mulVec (hπ : IsContRep π) (a b : ι) (u : Pair J ι → ℂ) :
    dC (tensRep π) (Matrix.single a b 1) *ᵥ u = unc (tensorV (genOf π) a b (unc.symm u)) := by
  funext x
  have h2 : ∑ i', Matrix.single a b (1 : ℂ) x.snd i' * u ⟨x.fst, i'⟩ =
      (if x.snd = a then (unc.symm u : ι → J → ℂ) b else 0) x.fst := by
    by_cases h : x.snd = a
    · simp [Matrix.single_apply, h]
    · simp [h, Ne.symm h]
  rw [dC_tensRep hπ, Matrix.add_mulVec, Pi.add_apply, kronC_one_right_mulVec, kronC_one_left_mulVec, h2, unc_apply,
    tensorV_apply, Pi.add_apply]
  rfl

/-- `dπ(E_ab) ⊗ 1 − 1 ⊗ E_ba` on the vectors indexed by pairs is `tensorVdual (genOf π) a b` on families. -/
theorem dC_tensRepDual_single_mulVec (hπ : IsContRep π) (a b : ι) (u : Pair J ι → ℂ) :
    dC (tensRepDual π) (Matrix.single a b 1) *ᵥ u = unc (tensorVdual (genOf π) a b (unc.symm u)) := by
  funext x
  have h2 : ∑ i', (Matrix.single a b (1 : ℂ))ᵀ x.snd i' * u ⟨x.fst, i'⟩ =
      (if x.snd = b then (unc.symm u : ι → J → ℂ) a else 0) x.fst := by
    by_cases h : x.snd = b
    · simp [Matrix.single_apply, h]
    · simp [h, Ne.symm h]
  rw [dC_tensRepDual hπ, Matrix.sub_mulVec, Pi.sub_apply, kronC_one_right_mulVec, kronC_one_left_mulVec, h2,
    unc_apply, tensorVdual_apply, Pi.sub_apply]
  rfl

theorem dC_tensRep_single (hπ : IsContRep π) (a b : ι) :
    dC (tensRep π) (Matrix.single a b 1) = endFlat (tensorV (genOf π) a b) :=
  eq_endFlat (dC_tensRep_single_mulVec hπ a b)

theorem dC_tensRepDual_single (hπ : IsContRep π) (a b : ι) :
    dC (tensRepDual π) (Matrix.single a b 1) = endFlat (tensorVdual (genOf π) a b) :=
  eq_endFlat (dC_tensRepDual_single_mulVec hπ a b)

/-- A matrix over `End(ℂᴶ)` whose action on families commutes with the gl-family of `π ⊗ V` commutes with the Lie
algebra of `π ⊗ V`. -/
theorem flat_comm_of_commute_tensorV (hπ : IsContRep π) {X : Matrix ι ι (Module.End ℂ (J → ℂ))}
    (hX : ∀ c d, Commute (act X) (tensorV (genOf π) c d)) (c d : ι) :
    flat X * dC (tensRep π) (Matrix.single c d 1) = dC (tensRep π) (Matrix.single c d 1) * flat X := by
  rw [dC_tensRep_single hπ, flat, ← map_mul, ← map_mul, (hX c d).eq]

/-- A matrix over `End(ℂᴶ)` whose action on families commutes with the gl-family of `π ⊗ V*` commutes with the Lie
algebra of `π ⊗ V*`. -/
theorem flat_comm_of_commute_tensorVdual (hπ : IsContRep π) {X : Matrix ι ι (Module.End ℂ (J → ℂ))}
    (hX : ∀ c d, Commute (act X) (tensorVdual (genOf π) c d)) (c d : ι) :
    flat X * dC (tensRepDual π) (Matrix.single c d 1) = dC (tensRepDual π) (Matrix.single c d 1) * flat X := by
  rw [dC_tensRepDual_single hπ, flat, ← map_mul, ← map_mul, (hX c d).eq]

/-- **From the Lie algebra to the group, for `π ⊗ V`**: a matrix over `End(ℂᴶ)` whose action on families commutes
with the gl-family `tensorV (genOf π)` commutes with `π(g) ⊗ g` for all unitary `g`. -/
theorem flat_comm_group_of_commute_tensorV (hπ : IsContRep π) {X : Matrix ι ι (Module.End ℂ (J → ℂ))}
    (hX : ∀ c d, Commute (act X) (tensorV (genOf π) c d)) (g : Matrix ι ι ℂ) (hg : g ∈ unitarySet ι) :
    flat X * tensRep π g = tensRep π g * flat X :=
  intertwiner_of_lie (isContRep_tensRep hπ) (isContRep_tensRep hπ) _
    (commute_dC_of_single (isContRep_tensRep hπ) (flat_comm_of_commute_tensorV hπ hX)) g hg

/-- **From the Lie algebra to the group, for `π ⊗ V*`**: a matrix over `End(ℂᴶ)` whose action on families commutes
with the gl-family `tensorVdual (genOf π)` commutes with `π(g) ⊗ conj(g)` for all unitary `g`. -/
theorem flat_comm_group_of_commute_tensorVdual (hπ : IsContRep π) {X : Matrix ι ι (Module.End ℂ (J → ℂ))}
    (hX : ∀ c d, Commute (act X) (tensorVdual (genOf π) c d)) (g : Matrix ι ι ℂ) (hg : g ∈ unitarySet ι) :
    flat X * tensRepDual π g = tensRepDual π g * flat X :=
  intertwiner_of_lie (isContRep_tensRepDual hπ) (isContRep_tensRepDual hπ) _
    (commute_dC_of_single (isContRep_tensRepDual hπ) (flat_comm_of_commute_tensorVdual hπ hX)) g hg

/-- **`act 𝔸ᵀ` commutes with the group** `π(g) ⊗ g`, for `𝔸 = (dπ(E_ik))`. -/
theorem flat_transpose_comm_group (hπ : IsContRep π) (g : Matrix ι ι ℂ) (hg : g ∈ unitarySet ι) :
    flat (of (genOf π))ᵀ * tensRep π g = tensRep π g * flat (of (genOf π))ᵀ :=
  flat_comm_group_of_commute_tensorV hπ (act_transpose_comm_tensorV (isGlFamily_genOf hπ)) g hg

/-- **`act 𝔸` commutes with the group** `π(g) ⊗ conj(g)`, for `𝔸 = (dπ(E_ik))`. -/
theorem flat_of_comm_group (hπ : IsContRep π) (g : Matrix ι ι ℂ) (hg : g ∈ unitarySet ι) :
    flat (of (genOf π)) * tensRepDual π g = tensRepDual π g * flat (of (genOf π)) :=
  flat_comm_group_of_commute_tensorVdual hπ (act_comm_tensorVdual (isGlFamily_genOf hπ)) g hg

/-- The projectors of `π ⊗ V` commute with the Lie algebra. -/
theorem flat_plusProj_comm (hπ : IsContRep π) (a : ι → ℤ) (i c d : ι) :
    flat (plusProj (genOf π) a i) * dC (tensRep π) (Matrix.single c d 1) =
      dC (tensRep π) (Matrix.single c d 1) * flat (plusProj (genOf π) a i) :=
  flat_comm_of_commute_tensorV hπ (commute_plusProj_tensorV (isGlFamily_genOf hπ) a i) c d

/-- The projectors of `π ⊗ V*` commute with the Lie algebra. -/
theorem flat_minusProj_comm (hπ : IsContRep π) (a : ι → ℤ) (i c d : ι) :
    flat (minusProj (genOf π) a i) * dC (tensRepDual π) (Matrix.single c d 1) =
      dC (tensRepDual π) (Matrix.single c d 1) * flat (minusProj (genOf π) a i) :=
  flat_comm_of_commute_tensorVdual hπ (commute_minusProj_tensorVdual (isGlFamily_genOf hπ) a i) c d

/-- **The projectors of `π ⊗ V` commute with the group.** -/
theorem flat_plusProj_comm_group (hπ : IsContRep π) (a : ι → ℤ) (i : ι) (g : Matrix ι ι ℂ)
    (hg : g ∈ unitarySet ι) :
    flat (plusProj (genOf π) a i) * tensRep π g = tensRep π g * flat (plusProj (genOf π) a i) :=
  flat_comm_group_of_commute_tensorV hπ (commute_plusProj_tensorV (isGlFamily_genOf hπ) a i) g hg

/-- **The projectors of `π ⊗ V*` commute with the group.** -/
theorem flat_minusProj_comm_group (hπ : IsContRep π) (a : ι → ℤ) (i : ι) (g : Matrix ι ι ℂ)
    (hg : g ∈ unitarySet ι) :
    flat (minusProj (genOf π) a i) * tensRepDual π g = tensRepDual π g * flat (minusProj (genOf π) a i) :=
  flat_comm_group_of_commute_tensorVdual hπ (commute_minusProj_tensorVdual (isGlFamily_genOf hπ) a i) g hg

/-! ## Invariant forms -/

omit [LinearOrder ι] [DecidableEq (Pair J ι)] [DecidableEq J] in
/-- An invariant form `G` of `π` gives the invariant form `G ⊗ 1` of `π ⊗ V`. -/
theorem gram_tensRep [DecidableEq ι] {G : Matrix J J ℂ} (hG : ∀ g ∈ unitarySet ι, (π g)ᴴ * G * π g = G)
    (g : Matrix ι ι ℂ) (hg : g ∈ unitarySet ι) :
    (tensRep π g)ᴴ * kronC G 1 * tensRep π g = kronC G 1 := by
  have hg' : gᴴ * g = 1 := hg
  rw [tensRep, kronC_conjTranspose, kronC_mul, kronC_mul, hG g hg, Matrix.mul_one, hg']

omit [LinearOrder ι] [DecidableEq (Pair J ι)] [DecidableEq J] in
/-- An invariant form `G` of `π` gives the invariant form `G ⊗ 1` of `π ⊗ V*`. -/
theorem gram_tensRepDual [DecidableEq ι] {G : Matrix J J ℂ} (hG : ∀ g ∈ unitarySet ι, (π g)ᴴ * G * π g = G)
    (g : Matrix ι ι ℂ) (hg : g ∈ unitarySet ι) :
    (tensRepDual π g)ᴴ * kronC G 1 * tensRepDual π g = kronC G 1 := by
  have hg' : gᴴ * g = 1 := hg
  have h1 : (g.map (starRingEnd ℂ))ᴴ * g.map (starRingEnd ℂ) = 1 := by
    have h2 : (g.map (starRingEnd ℂ))ᴴ = gᴴ.map (starRingEnd ℂ) := by
      ext a b
      simp [conjTranspose_apply]
    rw [h2, ← Matrix.map_mul, hg', Matrix.map_one _ (map_zero _) (map_one _)]
  rw [tensRepDual, kronC_conjTranspose, kronC_mul, kronC_mul, hG g hg, Matrix.mul_one, h1]

/-! ## The weight of a highest weight vector fixed by a projector -/

variable {β : (J → ℂ) → (J → ℂ) → ℂ} {v : J → ℂ} {a : ι → ℤ}

/-- **A highest weight vector of `π ⊗ V` fixed by the projector of the row `i` has weight `a + e_i`.** -/
theorem weight_of_fixed_plus (hπ : IsContRep π) (h : IsUnitaryHWForm β (genOf π) v a) (i : ι) (w : Pair J ι → ℂ)
    (hw0 : w ≠ 0) (hPw : flat (plusProj (genOf π) a i) *ᵥ w = w)
    (hd : ∀ k, ∃ c : ℂ, dC (tensRep π) (Matrix.single k k 1) *ᵥ w = c • w)
    (hr : ∀ k l, k < l → dC (tensRep π) (Matrix.single k l 1) *ᵥ w = 0) (k : ι) :
    dC (tensRep π) (Matrix.single k k 1) *ᵥ w = ((a k : ℂ) + if k = i then 1 else 0) • w := by
  set w' : ι → J → ℂ := unc.symm w with hw'
  have hww : unc w' = w := unc.apply_symm_apply w
  have hw'0 : w' ≠ 0 := fun h0 => hw0 (by rw [← hww, h0, map_zero])
  have hr' : ∀ k l, k < l → tensorV (genOf π) k l w' = 0 := by
    intro k l hkl
    have h1 := hr k l hkl
    rw [dC_tensRep_single_mulVec hπ] at h1
    exact unc.injective (h1.trans (map_zero _).symm)
  have hd' : ∀ k, ∃ c : ℂ, tensorV (genOf π) k k w' = c • w' := by
    intro k
    obtain ⟨c, hc⟩ := hd k
    rw [dC_tensRep_single_mulVec hπ] at hc
    refine ⟨c, unc.injective ?_⟩
    rw [hc, map_smul, hww]
  obtain ⟨k₀, -, -, -, hwt, hact⟩ := h.hw_tensorV w' hw'0 hr' hd'
  have hP' : act (plusProj (genOf π) a i) w' = w' := by
    apply unc.injective
    rw [← flat_mulVec, hPw, hww]
  have h2 := act_transpose_act_plusProj h i w'
  rw [hP', hact] at h2
  have h3 : ((ell a k₀ : ℂ) + 1) = (ell a i : ℂ) + 1 := smul_left_injective ℂ hw'0 h2
  have h4 : k₀ = i := h.ell_injective (by exact_mod_cast add_right_cancel h3)
  rw [dC_tensRep_single_mulVec hπ, hwt k, h4, map_smul, hww]

/-- **A highest weight vector of `π ⊗ V*` fixed by the projector of the row `i` has weight `a − e_i`.** -/
theorem weight_of_fixed_minus (hπ : IsContRep π) (h : IsUnitaryHWForm β (genOf π) v a) (i : ι)
    (w : Pair J ι → ℂ) (hw0 : w ≠ 0) (hPw : flat (minusProj (genOf π) a i) *ᵥ w = w)
    (hd : ∀ k, ∃ c : ℂ, dC (tensRepDual π) (Matrix.single k k 1) *ᵥ w = c • w)
    (hr : ∀ k l, k < l → dC (tensRepDual π) (Matrix.single k l 1) *ᵥ w = 0) (k : ι) :
    dC (tensRepDual π) (Matrix.single k k 1) *ᵥ w = ((a k : ℂ) - if k = i then 1 else 0) • w := by
  set w' : ι → J → ℂ := unc.symm w with hw'
  have hww : unc w' = w := unc.apply_symm_apply w
  have hw'0 : w' ≠ 0 := fun h0 => hw0 (by rw [← hww, h0, map_zero])
  have hr' : ∀ k l, k < l → tensorVdual (genOf π) k l w' = 0 := by
    intro k l hkl
    have h1 := hr k l hkl
    rw [dC_tensRepDual_single_mulVec hπ] at h1
    exact unc.injective (h1.trans (map_zero _).symm)
  have hd' : ∀ k, ∃ c : ℂ, tensorVdual (genOf π) k k w' = c • w' := by
    intro k
    obtain ⟨c, hc⟩ := hd k
    rw [dC_tensRepDual_single_mulVec hπ] at hc
    refine ⟨c, unc.injective ?_⟩
    rw [hc, map_smul, hww]
  obtain ⟨k₀, -, -, -, hwt, hact⟩ := h.hw_tensorVdual w' hw'0 hr' hd'
  have hP' : act (minusProj (genOf π) a i) w' = w' := by
    apply unc.injective
    rw [← flat_mulVec, hPw, hww]
  have h2 := act_act_minusProj h i w'
  rw [hP', hact] at h2
  have h3 : ((ell a k₀ : ℂ) + Fintype.card ι) = (ell a i : ℂ) + Fintype.card ι := smul_left_injective ℂ hw'0 h2
  have h4 : k₀ = i := h.ell_injective (by exact_mod_cast add_right_cancel h3)
  rw [dC_tensRepDual_single_mulVec hπ, hwt k, h4, map_smul, hww]

/-! ## Separation -/

variable {JC : Type} [Fintype JC] [DecidableEq JC] {πC : Matrix ι ι ℂ → Matrix JC JC ℂ}

/-- **Separation for `π ⊗ V`.** Let `(ℂᴶ, genOf π)` be a unitary highest weight module of weight `a`, with an
invariant positive definite form `G`, and let `π_C` be irreducible with an invariant positive definite form and a
highest weight vector `v₀` of weight `a + e_i`. Then for every `x ≠ 0` fixed by the projector of the row `i` there is
a matrix `φ` with `φ (π(g) ⊗ g) = π_C(g) φ` for all unitary `g` and `φ x ≠ 0`. -/
theorem exists_intertwiner_plus (hπ : IsContRep π) (hπC : IsContRep πC)
    (hirr : ∀ S : Submodule ℂ (JC → ℂ), (∀ g ∈ unitarySet ι, ∀ u ∈ S, πC g *ᵥ u ∈ S) → S = ⊥ ∨ S = ⊤)
    {G : Matrix J J ℂ} {GC : Matrix JC JC ℂ} (hG : G.PosDef) (hGC : GC.PosDef)
    (hGinv : ∀ g ∈ unitarySet ι, (π g)ᴴ * G * π g = G) (hGCinv : ∀ g ∈ unitarySet ι, (πC g)ᴴ * GC * πC g = GC)
    (h : IsUnitaryHWForm β (genOf π) v a) (i : ι) {v₀ : JC → ℂ} (hv₀ : v₀ ≠ 0)
    (hwt : ∀ k, dC πC (Matrix.single k k 1) *ᵥ v₀ = ((a k : ℂ) + if k = i then 1 else 0) • v₀)
    (hraise : ∀ k l, k < l → dC πC (Matrix.single k l 1) *ᵥ v₀ = 0) (x : Pair J ι → ℂ) (hx0 : x ≠ 0)
    (hPx : flat (plusProj (genOf π) a i) *ᵥ x = x) :
    ∃ φ : Matrix JC (Pair J ι) ℂ, (∀ g ∈ unitarySet ι, φ * tensRep π g = πC g * φ) ∧ φ *ᵥ x ≠ 0 := by
  obtain ⟨φ, hφ, hφx⟩ := exists_lie_intertwiner_apply_ne_zero (isContRep_tensRep hπ) hπC hirr hv₀ hwt hraise
    (flat_plusProj_comm hπ a i) (fun w hw0 hPw hd hr => weight_of_fixed_plus hπ h i w hw0 hPw hd hr)
    (posDef_kronC_one hG) hGC (gram_tensRep hGinv) hGCinv x hx0 hPx
  exact ⟨φ, intertwiner_of_lie (isContRep_tensRep hπ) hπC φ hφ, hφx⟩

/-- **Separation for `π ⊗ V*`.** The same as `exists_intertwiner_plus`, for `π ⊗ V*`, the projectors `minusProj` and
a highest weight vector `v₀` of weight `a − e_i`. -/
theorem exists_intertwiner_minus (hπ : IsContRep π) (hπC : IsContRep πC)
    (hirr : ∀ S : Submodule ℂ (JC → ℂ), (∀ g ∈ unitarySet ι, ∀ u ∈ S, πC g *ᵥ u ∈ S) → S = ⊥ ∨ S = ⊤)
    {G : Matrix J J ℂ} {GC : Matrix JC JC ℂ} (hG : G.PosDef) (hGC : GC.PosDef)
    (hGinv : ∀ g ∈ unitarySet ι, (π g)ᴴ * G * π g = G) (hGCinv : ∀ g ∈ unitarySet ι, (πC g)ᴴ * GC * πC g = GC)
    (h : IsUnitaryHWForm β (genOf π) v a) (i : ι) {v₀ : JC → ℂ} (hv₀ : v₀ ≠ 0)
    (hwt : ∀ k, dC πC (Matrix.single k k 1) *ᵥ v₀ = ((a k : ℂ) - if k = i then 1 else 0) • v₀)
    (hraise : ∀ k l, k < l → dC πC (Matrix.single k l 1) *ᵥ v₀ = 0) (x : Pair J ι → ℂ) (hx0 : x ≠ 0)
    (hPx : flat (minusProj (genOf π) a i) *ᵥ x = x) :
    ∃ φ : Matrix JC (Pair J ι) ℂ, (∀ g ∈ unitarySet ι, φ * tensRepDual π g = πC g * φ) ∧ φ *ᵥ x ≠ 0 := by
  obtain ⟨φ, hφ, hφx⟩ := exists_lie_intertwiner_apply_ne_zero (isContRep_tensRepDual hπ) hπC hirr hv₀ hwt hraise
    (flat_minusProj_comm hπ a i) (fun w hw0 hPw hd hr => weight_of_fixed_minus hπ h i w hw0 hPw hd hr)
    (posDef_kronC_one hG) hGC (gram_tensRepDual hGinv) hGCinv x hx0 hPx
  exact ⟨φ, intertwiner_of_lie (isContRep_tensRepDual hπ) hπC φ hφ, hφx⟩

end Rep

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
