import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Model
import TheoryLayer.Proofs.HighestWeight.Classification
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Index
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Tensor

/-!
# The irreducible representations of the book are unitary highest weight modules

Untrusted proof code. Let `A` be an irreducible representation of `U(n)` on `ℂᴶ` in the sense of the book
`HighestWeight`, with a highest weight vector `v` of weight `a`. Write `π = repMatrix A` for `A` as a function of
Mathlib's matrices and `dπ` for its complexified derivative (`dC`).

* `gen A i k`: the operator `dA(E_ik)` on `ℂᴶ` (Mathlib's complex numbers).
* `exists_gram`: **an invariant inner product.** There is a positive definite Hermitian matrix `G` with
  `A(g)* G A(g) = G` for all unitary `g`. Proof: `a` is dominant, so by uniqueness (the claim `HighestWeightUnique`)
  `A` is conjugate to the twisted Schur module `det^E ⊗ S_κ` of the compact edition, and the Schur matrices of
  unitary matrices preserve the Gram form of the Schur module (`schur1_unitary`); `|det g| = 1`. (No integration over
  the group is needed.)
* `gramForm G x y = x* G y`, a positive definite Hermitian form (`isPosDefForm_gramForm`).
* `isUnitaryHWForm_gen`: **`(ℂᴶ, gen A, v, a)` is a unitary highest weight module** for the form of `G`
  (`Pieri.IsUnitaryHWForm`): the gl-relations because `dπ` respects commutators; `dA(E_ik)* = dA(E_ki)` by
  `gram_dC`; the weight and the raising operators by `weight_C`, `raising_C`; and `v` is cyclic because a subspace
  invariant under the Lie algebra is invariant under the group (`mem_of_lie_invariant'`), and `A` is irreducible.
* **B1**: the conclusions of the folder `Pieri` for `gen A` and `wtZ a`: `gen_antitone`, `gen_reduced_crossing`,
  `gen_aeval_transpose_cPlus`, `gen_aeval_cMinus`, `gen_trace_aeval_scalar`, `gen_trace_aeval_transpose_scalar`,
  `gen_casimir_eq`, and for the projectors `plusProj (gen A) (wtZ a) i`, `minusProj (gen A) (wtZ a) i` of
  `Projectors.lean`: they are idempotent, pairwise orthogonal, sum to `1` over the allowed rows, project onto the
  eigenspaces of `act 𝔸ᵀ`, `act 𝔸`, and are self-adjoint for the invariant inner product.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.Representations (IsIrreducible IsIntertwiner AreIsomorphic zero)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight
  IsHighestWeightVector)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (repMatrix repMatrix_val repMatrix_toU toU toMatrix_toU IsContRep unitarySet
  isContRep_repMatrix dC)
open TheoryLayer.Proofs.HighestWeight (rep toMatrix_rep rep_isRepresentation weylMat schur1_unitary toVec
  toVec_ne_zero irreducible_C weight_C raising_C mem_of_lie_invariant' irreducibleHasHighestWeight)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Pieri
open Matrix Polynomial
open scoped ComplexOrder

/-! ## Positive definite Hermitian matrices as forms -/

section GramForm

variable {J : Type} [Fintype J]

/-- The Hermitian form `x* G y` of a matrix `G`. -/
def gramForm (G : Matrix J J ℂ) (x y : J → ℂ) : ℂ := star x ⬝ᵥ (G *ᵥ y)

/-- The form of a positive definite Hermitian matrix is a positive definite Hermitian form. -/
theorem isPosDefForm_gramForm {G : Matrix J J ℂ} (hG : G.PosDef) : IsPosDefForm (gramForm G) where
  conj_symm x y := by
    unfold gramForm
    rw [starRingEnd_apply, ← Matrix.star_dotProduct_star, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      hG.isHermitian.eq]
  add_left x y z := by
    unfold gramForm
    rw [star_add, add_dotProduct]
  smul_left x y r := by
    unfold gramForm
    rw [star_smul, smul_dotProduct, smul_eq_mul, starRingEnd_apply]
  re_nonneg x := hG.posSemidef.re_dotProduct_nonneg x
  definite x hx := by
    by_contra h
    have h1 := hG.dotProduct_mulVec_pos h
    unfold gramForm at hx
    rw [hx] at h1
    exact lt_irrefl _ h1

/-- `(D x)* G y = x* G (D' y)` if `D* G = G D'`. -/
theorem gramForm_adjoint {G D D' : Matrix J J ℂ} (h : Dᴴ * G = G * D') (x y : J → ℂ) :
    gramForm G (D *ᵥ x) y = gramForm G x (D' *ᵥ y) := by
  unfold gramForm
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec]

end GramForm

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {n : N.Z} [TheoryLayer.Sets.Finite (Index N n)]
  {J : Type} [TheoryLayer.Sets.Finite J] (A : Un N n → J → J → N.C)

/-- **The operator `dA(E_ik)`** on `ℂᴶ`, for a representation `A` of `U(n)` of the book. -/
def gen (i k : Index N n) : Module.End ℂ (J → ℂ) :=
  Matrix.toLin' (dC (repMatrix A) (Matrix.single i k 1))

theorem gen_apply (i k : Index N n) (u : J → ℂ) : gen A i k u = dC (repMatrix A) (Matrix.single i k 1) *ᵥ u :=
  rfl

theorem gen_eq_genOf : gen A = genOf (repMatrix A) := rfl

/-! ## An invariant inner product -/

omit [TheoryLayer.DiscreteSeries.Claims1] in
/-- The determinant of a unitary matrix has absolute value `1`. -/
theorem star_det_mul_det {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ} (hM : M ∈ unitarySet I) (E : ℤ) :
    star (M.det ^ E) * M.det ^ E = 1 := by
  have hM' : star M * M = 1 := hM
  have hd : star M.det * M.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul, hM', Matrix.det_one]
  rw [star_zpow₀, ← mul_zpow, hd, _root_.one_zpow]

/-- **An invariant inner product**: an irreducible representation of `U(n)` with a highest weight vector has a
positive definite Hermitian matrix `G` with `A(g)* G A(g) = G` for all unitary `g`. -/
theorem exists_gram (hA : IsRepresentationOfUn A) (hirr : IsIrreducible N A) {a : Weight N n}
    (hw : HasHighestWeight A hA a) :
    ∃ G : Matrix J J ℂ, G.PosDef ∧ ∀ g ∈ unitarySet (Index N n), (repMatrix A g)ᴴ * G * repMatrix A g = G := by
  classical
  have ha : IsDominant a := (irreducibleHasHighestWeight N n J A hA hirr).2.2 a hw
  obtain ⟨κ, E, e, -, hirrS, hhwS⟩ := Model.exists_schur a ha
  obtain ⟨A', ⟨B', hAB⟩, hint⟩ := (inferInstance : TheoryLayer.HighestWeight.Claims).highestWeightUnique N n
    (TheoryLayer.Proofs.HighestWeight.Idx (Index N n) κ) J (fun g => rep N κ E g.val) A
    (rep_isRepresentation N κ E) hA a hirrS hhwS hirr hw
  rw [isInverse_iff] at hAB
  set T : Matrix J (TheoryLayer.Proofs.HighestWeight.Idx (Index N n) κ) ℂ := (Matrix.of A').map (complexHom N)
    with hT
  set T' : Matrix (TheoryLayer.Proofs.HighestWeight.Idx (Index N n) κ) J ℂ := (Matrix.of B').map (complexHom N)
    with hT'
  have hT'T : T' * T = 1 := by
    rw [hT, hT', ← Matrix.map_mul, hAB.2, Matrix.map_one _ (map_zero _) (map_one _)]
  have hTT' : T * T' = 1 := by
    rw [hT, hT', ← Matrix.map_mul, hAB.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hint' : ∀ M ∈ unitarySet (Index N n), repMatrix A M * T = T * weylMat κ E M := by
    intro M hM
    have h := hint (toU N hM)
    rw [product_eq, product_eq] at h
    have h2 := congrArg (fun X : Matrix J (TheoryLayer.Proofs.HighestWeight.Idx (Index N n) κ) N.C =>
      X.map (complexHom N)) h
    simp only [Matrix.map_mul] at h2
    have e1 : (Matrix.of fun i j => rep N κ E (toU N hM).val i j).map (complexHom N) = weylMat κ E M := by
      have := toMatrix_rep N κ E (toU N hM).val
      rw [toMatrix_toU] at this
      rw [← this]
      rfl
    have e2 : (Matrix.of fun i j => A (toU N hM) i j).map (complexHom N) = repMatrix A M := by
      rw [repMatrix_toU]
      rfl
    rw [e1, e2] at h2
    exact h2.symm
  have hT'int : ∀ M ∈ unitarySet (Index N n), T' * repMatrix A M = weylMat κ E M * T' := by
    intro M hM
    calc T' * repMatrix A M = T' * (repMatrix A M * T) * T' := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hTT', Matrix.mul_one]
      _ = (T' * T) * weylMat κ E M * T' := by
          rw [hint' M hM]
          simp only [Matrix.mul_assoc]
      _ = weylMat κ E M * T' := by rw [hT'T, Matrix.one_mul]
  set G₀ : Matrix (TheoryLayer.Proofs.HighestWeight.Idx (Index N n) κ)
    (TheoryLayer.Proofs.HighestWeight.Idx (Index N n) κ) ℂ := weylGramOver with hG₀def
  have hG₀ : G₀.PosDef := weylGram_posDef
  have hS : ∀ M ∈ unitarySet (Index N n), (weylMat κ E M)ᴴ * G₀ * weylMat κ E M = G₀ := by
    intro M hM
    have hM' : Mᴴ * M = 1 := hM
    have h1 := schur1_unitary κ M hM'
    have h2 := star_det_mul_det hM E
    simp only [weylMat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [h1, mul_comm, h2, one_smul]
  have hinj : Function.Injective T'.mulVec := by
    intro u u' h
    have h1 := congrArg (fun z => T *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, hTT'] using h1
  refine ⟨T'ᴴ * G₀ * T', hG₀.conjTranspose_mul_mul_same hinj, fun g hg => ?_⟩
  calc (repMatrix A g)ᴴ * (T'ᴴ * G₀ * T') * repMatrix A g
      = (T' * repMatrix A g)ᴴ * G₀ * (T' * repMatrix A g) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = T'ᴴ * ((weylMat κ E g)ᴴ * G₀ * weylMat κ E g) * T' := by
        rw [hT'int g hg]
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = T'ᴴ * G₀ * T' := by rw [hS g hg]

/-! ## The unitary highest weight module -/

/-- **An irreducible representation of the book with a highest weight vector is a unitary highest weight module**
for the form of an invariant positive definite Hermitian matrix. -/
theorem isUnitaryHWForm_gen (hA : IsRepresentationOfUn A) (hirr : IsIrreducible N A) {a : Weight N n}
    {v : J → N.C} (hv : IsHighestWeightVector A hA a v) {G : Matrix J J ℂ} (hG : G.PosDef)
    (hGinv : ∀ g ∈ unitarySet (Index N n), (repMatrix A g)ᴴ * G * repMatrix A g = G) :
    IsUnitaryHWForm (gramForm G) (gen A) (toVec v) (wtZ a) where
  form := isPosDefForm_gramForm hG
  gl := isGlFamily_genOf (isContRep_repMatrix A hA)
  adj i j x y := by
    have h := gram_dC (isContRep_repMatrix A hA) hGinv (Matrix.single i j 1)
    rw [Matrix.conjTranspose_single, star_one] at h
    exact gramForm_adjoint h x y
  ne_zero := toVec_ne_zero hv.1
  weight k := weight_C A hA a v hv.2.1 k
  raise i j hij := raising_C A hA v i j (hv.2.2 i j ((index_lt_iff i j).1 hij))
  cyclic W hvW hW := by
    have hπ := isContRep_repMatrix A hA
    have hWZ : ∀ Z, ∀ u ∈ W, dC (repMatrix A) Z *ᵥ u ∈ W := by
      intro Z u hu
      rw [dC_eq_sum hπ Z]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
      exact W.sum_mem fun c _ => W.sum_mem fun d _ => W.smul_mem _ (hW c d u hu)
    rcases irreducible_C A hirr W (fun g hg u hu => mem_of_lie_invariant' hπ W hWZ g hg u hu) with h | h
    · exfalso
      rw [h, Submodule.mem_bot] at hvW
      exact toVec_ne_zero hv.1 hvW
    · exact h

/-- **B1.** For an irreducible representation `A` of `U(n)` of the book with highest weight `a`: there are a
positive definite Hermitian matrix `G`, invariant under `A`, and a vector `v` such that `(ℂᴶ, gen A, v, wtZ a)` is a
unitary highest weight module for the form of `G`. -/
theorem exists_isUnitaryHWForm (hA : IsRepresentationOfUn A) (hirr : IsIrreducible N A) {a : Weight N n}
    (hw : HasHighestWeight A hA a) :
    ∃ (G : Matrix J J ℂ) (v : J → ℂ), G.PosDef ∧
      (∀ g ∈ unitarySet (Index N n), (repMatrix A g)ᴴ * G * repMatrix A g = G) ∧
      IsUnitaryHWForm (gramForm G) (gen A) v (wtZ a) := by
  obtain ⟨G, hG, hGinv⟩ := exists_gram A hA hirr hw
  obtain ⟨v, hv⟩ := hw
  exact ⟨G, toVec v, hG, hGinv, isUnitaryHWForm_gen A hA hirr hv hG hGinv⟩

/-! ## B1: the conclusions of the folder `Pieri` for the representations of the book -/

section B1

variable {A} (hA : IsRepresentationOfUn A) (hirr : IsIrreducible N A) {a : Weight N n}
  (hw : HasHighestWeight A hA a)

include hirr hw

/-- The highest weight is weakly decreasing. -/
theorem gen_antitone {i j : Index N n} (hij : i ≤ j) : wtZ a j ≤ wtZ a i := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact h.antitone hij

/-- **B1, the reduced crossing identity** for the matrix `𝔸 = (dA(E_ik))` of the generators. -/
theorem gen_reduced_crossing (z : ℂ) :
    (aeval (of (gen A)) (Crossing.divDiff (cMinus (wtZ a)) z))ᵀ =
      aeval (of (gen A))ᵀ (Crossing.divDiff (cPlus (wtZ a)) (z - Fintype.card (Index N n))) := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact h.reduced_crossing z

/-- **B1, the characteristic identity** `Π_{k : IsPlus} (𝔸ᵀ − (l_k + 1)) = 0`. -/
theorem gen_aeval_transpose_cPlus : aeval (of (gen A))ᵀ (cPlus (wtZ a)) = 0 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact h.aeval_transpose_cPlus

/-- **B1, the characteristic identity** `Π_{i : IsMinus} (𝔸 − (l_i + p)) = 0`. -/
theorem gen_aeval_cMinus : aeval (of (gen A)) (cMinus (wtZ a)) = 0 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact h.aeval_cMinus

/-- **B1.** The trace of a polynomial in `𝔸` is a scalar. -/
theorem gen_trace_aeval_scalar (φ : ℂ[X]) : ∃ c : ℂ, trace (aeval (of (gen A)) φ) = c • 1 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact h.trace_aeval_scalar φ

/-- **B1.** The trace of a polynomial in `𝔸ᵀ` is a scalar. -/
theorem gen_trace_aeval_transpose_scalar (φ : ℂ[X]) : ∃ c : ℂ, trace (aeval (of (gen A))ᵀ φ) = c • 1 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact h.trace_aeval_transpose_scalar φ

/-- **B1, the Casimir** `Σ_{i,k} dA(E_ik) dA(E_ki)` is the scalar `cas(a)`. -/
theorem gen_casimir_eq : ∑ i, ∑ k, gen A i k * gen A k i = cas (fun k => (wtZ a k : ℂ)) • 1 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact h.casimir_eq

/-- **B1.** The projectors of `A ⊗ V` sum to `1` over the rows which may receive a box. -/
theorem gen_plusProj_sum : ∑ i ∈ Finset.univ.filter (IsPlus (wtZ a)), plusProj (gen A) (wtZ a) i = 1 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact plusProj_sum h

/-- **B1.** The projectors of `A ⊗ V` are idempotent. -/
theorem gen_plusProj_mul_self {i : Index N n} (hi : IsPlus (wtZ a) i) :
    plusProj (gen A) (wtZ a) i * plusProj (gen A) (wtZ a) i = plusProj (gen A) (wtZ a) i := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact plusProj_mul_self h hi

/-- **B1.** The projectors of `A ⊗ V` for different rows have product `0`. -/
theorem gen_plusProj_mul_of_ne {i j : Index N n} (hij : i ≠ j) :
    plusProj (gen A) (wtZ a) i * plusProj (gen A) (wtZ a) j = 0 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact plusProj_mul_of_ne h hij

/-- **B1.** `𝔸ᵀ plusProj_i = (l_i + 1) plusProj_i`. -/
theorem gen_transpose_mul_plusProj (i : Index N n) :
    (of (gen A))ᵀ * plusProj (gen A) (wtZ a) i = ((ell (wtZ a) i : ℂ) + 1) • plusProj (gen A) (wtZ a) i := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact transpose_mul_plusProj h i

/-- **B1.** The projector of `A ⊗ V` for the row `i` is the identity on the eigenspace of `act 𝔸ᵀ` of eigenvalue
`l_i + 1`. -/
theorem gen_act_plusProj_of_eigen {i : Index N n} (hi : IsPlus (wtZ a) i) (w : Index N n → J → ℂ)
    (hw' : act (of (gen A))ᵀ w = ((ell (wtZ a) i : ℂ) + 1) • w) : act (plusProj (gen A) (wtZ a) i) w = w := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact act_plusProj_of_eigen h hi w hw'

/-- **B1.** The projectors of `A ⊗ V*` sum to `1` over the rows which may lose a box. -/
theorem gen_minusProj_sum : ∑ i ∈ Finset.univ.filter (IsMinus (wtZ a)), minusProj (gen A) (wtZ a) i = 1 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact minusProj_sum h

/-- **B1.** The projectors of `A ⊗ V*` are idempotent. -/
theorem gen_minusProj_mul_self {i : Index N n} (hi : IsMinus (wtZ a) i) :
    minusProj (gen A) (wtZ a) i * minusProj (gen A) (wtZ a) i = minusProj (gen A) (wtZ a) i := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact minusProj_mul_self h hi

/-- **B1.** The projectors of `A ⊗ V*` for different rows have product `0`. -/
theorem gen_minusProj_mul_of_ne {i j : Index N n} (hij : i ≠ j) :
    minusProj (gen A) (wtZ a) i * minusProj (gen A) (wtZ a) j = 0 := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact minusProj_mul_of_ne h hij

/-- **B1.** `𝔸 minusProj_i = (l_i + p) minusProj_i`. -/
theorem gen_mul_minusProj (i : Index N n) :
    of (gen A) * minusProj (gen A) (wtZ a) i =
      ((ell (wtZ a) i : ℂ) + Fintype.card (Index N n)) • minusProj (gen A) (wtZ a) i := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact mul_minusProj h i

/-- **B1.** The projector of `A ⊗ V*` for the row `i` is the identity on the eigenspace of `act 𝔸` of eigenvalue
`l_i + p`. -/
theorem gen_act_minusProj_of_eigen {i : Index N n} (hi : IsMinus (wtZ a) i) (w : Index N n → J → ℂ)
    (hw' : act (of (gen A)) w = ((ell (wtZ a) i : ℂ) + Fintype.card (Index N n)) • w) :
    act (minusProj (gen A) (wtZ a) i) w = w := by
  obtain ⟨G, v, -, -, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact act_minusProj_of_eigen h hi w hw'

/-- **B1.** The projectors are self-adjoint for an invariant inner product: there is an invariant positive definite
Hermitian matrix `G` such that all `plusProj_i` and `minusProj_i` are self-adjoint for the form
`Σ_i (w_i)* G w'_i` on `A ⊗ V` and `A ⊗ V*`. -/
theorem gen_proj_selfAdjoint :
    ∃ G : Matrix J J ℂ, G.PosDef ∧ (∀ g ∈ unitarySet (Index N n), (repMatrix A g)ᴴ * G * repMatrix A g = G) ∧
      (∀ (i : Index N n) (w w' : Index N n → J → ℂ), hermF (gramForm G) (act (plusProj (gen A) (wtZ a) i) w) w' =
        hermF (gramForm G) w (act (plusProj (gen A) (wtZ a) i) w')) ∧
      ∀ (i : Index N n) (w w' : Index N n → J → ℂ), hermF (gramForm G) (act (minusProj (gen A) (wtZ a) i) w) w' =
        hermF (gramForm G) w (act (minusProj (gen A) (wtZ a) i) w') := by
  obtain ⟨G, v, hG, hGinv, h⟩ := exists_isUnitaryHWForm A hA hirr hw
  exact ⟨G, hG, hGinv, hermF_plusProj h, hermF_minusProj h⟩

end B1

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
