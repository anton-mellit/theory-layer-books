import Mathlib
import TheoryLayer.Examples.HighestWeight
import TheoryLayer.Proofs.HighestWeight.Classification

/-!
# Proofs of the examples for the book `HighestWeight`

Untrusted proof code for `TheoryLayer/Examples/HighestWeight.lean`.

* `g ↦ g` and `g ↦ ḡ` are representations (`isRep_std`, `isRep_dual`): on Mathlib's matrices they are `M ↦ M` and
  `M ↦ M.map star`.
* **Irreducibility** (`irreducible_of_real`): a complex subspace invariant under the real unitary matrices (the
  diagonal sign matrices and the permutation matrices of transpositions) is `0` or everything; both representations
  agree with `g ↦ g` on real matrices.
* **The complexified derivatives** (`dC_std`, `dC_dual`): `g ↦ g` is the restriction of `M ↦ M`, and `g ↦ ḡ` the
  restriction of `M ↦ (M⁻¹)ᵀ` to the unitary matrices; their complex derivatives at `1` are `Z ↦ Z` and `Z ↦ −Zᵀ`
  (`complexDerivative_eq`). Weights are read off with `isWeightVector_of`, raising operators with `raising_of` and
  `raising_C` (proved in `HighestWeight/Classification.lean` and `HighestWeight/Unique.lean`).
-/

noncomputable section

namespace TheoryLayer.Proofs.Examples.HighestWeight

open scoped Matrix

/-! ## Mathlib: real unitary matrices act irreducibly -/

/-- A complex subspace invariant under the real unitary matrices is `0` or everything. -/
theorem invariant_real {ι : Type} [Fintype ι] [DecidableEq ι] (S : Submodule ℂ (ι → ℂ))
    (h : ∀ M : Matrix ι ι ℂ, star M * M = 1 → (∀ a b, star (M a b) = M a b) → ∀ v ∈ S, M *ᵥ v ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
  let D : Matrix ι ι ℂ := Matrix.diagonal fun a => if a = k then -1 else 1
  have hD : D *ᵥ v ∈ S := h D (by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1; funext a; by_cases ha : a = k <;> simp [ha])
    (fun a b => by simp only [D, Matrix.diagonal_apply]; split_ifs <;> simp) v hv
  have hk1 : Pi.single k 1 ∈ S := by
    have h2 := S.smul_mem ((2 * v k)⁻¹) (S.sub_mem hv hD)
    convert h2 using 1
    funext a
    by_cases ha : a = k
    · subst ha; simp [D, Matrix.mulVec_diagonal]
      have hk' : v a ≠ 0 := hk
      field_simp
      ring
    · simp [D, Matrix.mulVec_diagonal, ha]
  have hl : ∀ l, Pi.single l 1 ∈ S := by
    intro l
    let P : Matrix ι ι ℂ := Matrix.of fun a b => if Equiv.swap k l a = b then 1 else 0
    have := h P (by
        ext a b
        simp only [P, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp [apply_ite star]
          rw [Finset.sum_eq_single (Equiv.swap k l a)] <;> simp
          intro c hc h'; exact (hc (by rw [← h', Equiv.swap_apply_self])).elim
        · simp [apply_ite star, hab]
          refine Finset.sum_eq_zero fun x _ => ?_
          split_ifs with h1 h2
          · exact (hab (h2.symm.trans h1)).elim
          · rfl
          · rfl)
      (fun a b => by simp only [P, Matrix.of_apply]; split_ifs <;> simp) _ hk1
    convert this using 1
    funext a
    simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply]
    simp [Equiv.swap_apply_eq_iff]
  refine Submodule.eq_top_iff'.2 fun u => ?_
  rw [pi_eq_sum_univ u]
  refine S.sum_mem fun l _ => S.smul_mem _ ?_
  convert hl l using 1
  funext j
  simp [Pi.single_apply, eq_comm]

/-! ## Mathlib: the derivative of `M ↦ (M⁻¹)ᵀ` -/

/-- The transpose as a continuous linear map. -/
noncomputable def transCLM (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℂ →L[ℂ] Matrix I I ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv I I ℂ ℂ).toLinearMap

theorem transCLM_apply {I : Type} [Fintype I] [DecidableEq I] (Z : Matrix I I ℂ) : transCLM I Z = Zᵀ := rfl

theorem hasFDerivAt_invT {I : Type} [Fintype I] [DecidableEq I] :
    HasFDerivAt (fun M : Matrix I I ℂ => (M⁻¹)ᵀ) (-transCLM I) 1 := by
  have e : (fun M : Matrix I I ℂ => (M⁻¹)ᵀ) = transCLM I ∘ Ring.inverse := by
    funext M; simp [transCLM_apply, Matrix.nonsing_inv_eq_ringInverse]
  rw [e]
  open scoped Matrix.Norms.Operator in
  have h2 := (transCLM I).hasFDerivAt.comp (1 : Matrix I I ℂ)
    (by simpa using hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : (Matrix I I ℂ)ˣ))
  convert h2 using 1 <;> try rfl
  apply heq_of_eq
  refine ContinuousLinearMap.ext fun Z => ?_
  erw [ContinuousLinearMap.comp_apply, neg_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  refine Matrix.ext fun a b => ?_
  erw [transCLM_apply, transCLM_apply]
  simp

/-! ## The two representations -/

open TheoryLayer.Numbers (NumberSystem)
open TheoryLayer.Sets (Elem Interval)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.UnitaryGroup (conj U unitaryGroup matrixSpace unitarySpace)
open TheoryLayer.Representations (IsRepresentation IsIrreducible zero)
open TheoryLayer.LieAlgebra (complexDerivative)
open TheoryLayer.HighestWeight (Index Weight elementary Un IsRepresentationOfUn IsWeightVector
  IsHighestWeightVector HasHighestWeight)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra (finite_of_finite apply_eq identity_eq)
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product
  toMatrix_identity unitary_iff_toMatrix one_val mul_val unitaryMap toMathlib_unitarySpace complexHom_conj)
open TheoryLayer.Proofs.Topology1 (continuous_iff)
open TheoryLayer.Proofs.Representations (isIrreducible_iff complexEquiv)
open TheoryLayer.Proofs.LieAlgebra (repMatrix repMatrix_toU toU toMatrix_toU ofMatrix toMatrix_ofMatrix
  toMatrix_complexDerivative complexDerivative_eq toMathlib_matrixSpace dC unitarySet complexEquiv_apply)
open TheoryLayer.Proofs.HighestWeight (E toVec toVec_injective mulVec_toVec isWeightVector_of raising_of raising_C
  toMatrix_elementary)

section Reps

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I]

omit [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] in
/-- The matrix of complex conjugates, on Mathlib's side. -/
theorem toMatrix_conj (A : I → I → N.C) :
    toMatrix N (fun i j => conj (A i j)) = (toMatrix N A).map star := by
  ext i j
  simp [toMatrix_apply, complexHom_conj]

variable [TheoryLayer.Representations.Claims]

omit [Fintype I] [DecidableEq I] in
/-- **`g ↦ g` is a representation.** -/
theorem isRep_std :
    @IsRepresentation _ N (U N I) I _ (unitaryGroup N I) (unitarySpace N I) (fun g => g.val) := by
  refine @IsRepresentation.mk _ N (U N I) I _ (unitaryGroup N I) (unitarySpace N I) _ ?_ ?_ ?_
  · exact one_val
  · intro g h
    exact mul_val g h
  · rw [@continuous_iff _ _ (unitarySpace N I) (matrixSpace N I), toMathlib_unitarySpace, toMathlib_matrixSpace]
    let _ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
    exact continuous_induced_rng.2 continuous_induced_dom

/-- **`g ↦ ḡ` is a representation.** -/
theorem isRep_dual :
    @IsRepresentation _ N (U N I) I _ (unitaryGroup N I) (unitarySpace N I)
      (fun g => fun i j => conj (g.val i j)) := by
  refine @IsRepresentation.mk _ N (U N I) I _ (unitaryGroup N I) (unitarySpace N I) _ ?_ ?_ ?_
  · apply toMatrix_injective N
    show toMatrix N (fun i j => conj (((unitaryGroup N I).one).val i j)) = _
    rw [toMatrix_conj, one_val, toMatrix_identity]
    simp
  · intro g h
    apply toMatrix_injective N
    show toMatrix N (fun i j => conj (((unitaryGroup N I).mul g h).val i j)) = _
    rw [toMatrix_conj, mul_val, toMatrix_product, toMatrix_product, toMatrix_conj, toMatrix_conj]
    exact Matrix.map_mul (f := starRingEnd ℂ)
  · rw [@continuous_iff _ _ (unitarySpace N I) (matrixSpace N I), toMathlib_unitarySpace, toMathlib_matrixSpace]
    let _ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
    refine continuous_induced_rng.2 ?_
    have e : (toMatrix N ∘ fun g : U N I => fun i j => conj (g.val i j)) = fun g => (unitaryMap N I g).map star :=
      funext fun g => toMatrix_conj g.val
    rw [e]
    exact (continuous_induced_dom).matrix_map continuous_star

omit [Fintype I] [DecidableEq I] in
/-- **Irreducibility from Mathlib**: if every complex subspace invariant under the matrices `ρ g` is `0` or
everything, then `ρ` is irreducible. -/
theorem irreducible_of_C {J : Type} [TheoryLayer.Sets.Finite J] [Fintype J] [Nonempty J] (ρ : U N I → J → J → N.C)
    (h : ∀ S : Submodule ℂ (J → ℂ), (∀ g, ∀ v ∈ S, toMatrix N (ρ g) *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤) :
    IsIrreducible N ρ := by
  rw [isIrreducible_iff]
  refine ⟨?_, fun S hS => ?_⟩
  · obtain ⟨j⟩ := ‹Nonempty J›
    refine ⟨fun _ => 1, 0, fun h => ?_⟩
    exact (TheoryLayer.Fields.Field.isField (K := N.C)).zero_ne_one (congrFun h j).symm
  · have hT := h (TheoryLayer.Proofs.HighestWeight.pullSub N S) (fun g v hv => by
      rw [TheoryLayer.Proofs.HighestWeight.mem_pullSub] at hv ⊢
      have e : v = toVec (fun j => (complexEquiv N).symm (v j)) :=
        funext fun j => ((complexEquiv N).apply_symm_apply (v j)).symm
      rw [e, mulVec_toVec]
      have e2 : (fun j => (complexEquiv N).symm (toVec (Matrix.of (ρ g) *ᵥ fun j => (complexEquiv N).symm (v j)) j))
          = Matrix.of (ρ g) *ᵥ fun j => (complexEquiv N).symm (v j) :=
        funext fun j => (complexEquiv N).symm_apply_apply _
      rw [e2]
      exact hS g _ hv)
    rcases hT with hT | hT
    · left
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      have h1 : toVec u ∈ TheoryLayer.Proofs.HighestWeight.pullSub N S := by
        rw [TheoryLayer.Proofs.HighestWeight.mem_pullSub]
        simpa [toVec] using hu
      rw [hT, Submodule.mem_bot] at h1
      funext j
      exact (map_eq_zero_iff _ (complexEquiv N).injective).1 (congrFun h1 j)
    · right
      refine Submodule.eq_top_iff'.2 fun u => ?_
      have h1 : toVec u ∈ TheoryLayer.Proofs.HighestWeight.pullSub N S := hT ▸ Submodule.mem_top
      rw [TheoryLayer.Proofs.HighestWeight.mem_pullSub] at h1
      simpa [toVec] using h1

/-- `g ↦ g` is irreducible. -/
theorem irreducible_std [Nonempty I] : IsIrreducible N (fun g : U N I => g.val) :=
  irreducible_of_C _ fun S hS => invariant_real S fun M hM _ v hv => by
    have := hS (toU N (M := M) hM) v hv
    rwa [toMatrix_toU (N := N) (M := M) hM] at this

/-- `g ↦ ḡ` is irreducible. -/
theorem irreducible_dual [Nonempty I] : IsIrreducible N (fun g : U N I => fun i j => conj (g.val i j)) :=
  irreducible_of_C _ fun S hS => invariant_real S fun M hM hr v hv => by
    have := hS (toU N (M := M) hM) v hv
    rw [toMatrix_conj, toMatrix_toU (N := N) (M := M) hM] at this
    convert this using 2
    ext a b
    exact (hr a b).symm

end Reps

section Deriv

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I]
  [TheoryLayer.LieAlgebra.Claims]

/-- The complexified derivative of `g ↦ g`: `dρ(Z) = Z`. -/
theorem dC_std (Z : Matrix I I ℂ) : dC (repMatrix (fun g : U N I => g.val)) Z = Z := by
  have h1 := toMatrix_complexDerivative (fun g : U N I => g.val) isRep_std (ofMatrix N Z)
  have h2 := complexDerivative_eq (fun g : U N I => g.val) isRep_std id (ContinuousLinearMap.id ℂ _)
    (hasFDerivAt_id 1) (fun g => rfl) (ofMatrix N Z)
  rw [toMatrix_ofMatrix] at h1 h2
  rw [← h1, h2]
  rfl

/-- The complexified derivative of `g ↦ ḡ`: `dρ(Z) = −Zᵀ`. -/
theorem dC_dual (Z : Matrix I I ℂ) :
    dC (repMatrix (fun g : U N I => fun i j => conj (g.val i j))) Z = -Zᵀ := by
  have hF : ∀ g : U N I, toMatrix N (fun i j => conj (g.val i j)) = ((toMatrix N g.val)⁻¹)ᵀ := by
    intro g
    have hu := (unitary_iff_toMatrix N g.val).1 g.mem
    rw [toMatrix_conj, Matrix.inv_eq_left_inv hu]
    ext a b
    simp [Matrix.star_eq_conjTranspose]
  have h1 := toMatrix_complexDerivative _ isRep_dual (ofMatrix N Z)
  have h2 := complexDerivative_eq (fun g : U N I => fun i j => conj (g.val i j)) isRep_dual _ _
    hasFDerivAt_invT hF (ofMatrix N Z)
  rw [toMatrix_ofMatrix] at h1 h2
  rw [← h1, h2]
  rfl

end Deriv

/-! ## Weights and raising operators -/

section Weights

variable {N : NumberSystem} {n : N.Z} [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)]
  [DecidableEq (Index N n)] [TheoryLayer.LieAlgebra.Claims]

open Classical in
/-- The basis vector `e_c` (zero if there is no index `c`). -/
noncomputable def basis (c : N.Z) : Index N n → N.C := fun i => if i.val = c then 1 else 0

open Classical in
omit [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)] [DecidableEq (Index N n)] in
theorem toVec_basis (c : N.Z) : toVec (basis (n := n) c) = fun i => if i.val = c then (1 : ℂ) else 0 := by
  funext i
  simp only [toVec, basis]
  split_ifs <;> simp

omit [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)] [DecidableEq (Index N n)]
  [TheoryLayer.LieAlgebra.Claims] in
theorem val_eq_of (a b : Index N n) (c : N.Z) (ha : a.val = c) (hb : b.val = c) : a = b :=
  Elem.ext' (ha.trans hb.symm)

open Classical in
/-- `e_c` is a weight vector of weight `ε_c` in `g ↦ g`. -/
theorem weight_std (c : N.Z) :
    IsWeightVector (fun g : Un N n => g.val) (fun i => if i.val = c then 1 else 0) (basis c) := by
  refine isWeightVector_of _ isRep_std _ _ fun k => ?_
  rw [dC_std, toVec_basis]
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ((intEquiv N.Z (if k.val = c then 1 else 0) : ℤ) : ℂ) = if k.val = c then 1 else 0 := by
    split_ifs <;> simp
  rw [h1]
  by_cases hka : k = a
  · subst hka
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by simp [hka])]
    by_cases hk : k.val = c <;> by_cases ha : a.val = c <;> simp [hk, ha]
    exact hka (val_eq_of k a c hk ha)

open Classical in
/-- `e_c` is a weight vector of weight `−ε_c` in `g ↦ ḡ`. -/
theorem weight_dual (c : N.Z) :
    IsWeightVector (fun g : Un N n => fun i j => conj (g.val i j)) (fun i => if i.val = c then -1 else 0)
      (basis c) := by
  refine isWeightVector_of _ isRep_dual _ _ fun k => ?_
  rw [dC_dual, toVec_basis]
  funext a
  simp only [Matrix.transpose_single, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have h1 : ((intEquiv N.Z (if k.val = c then -1 else 0) : ℤ) : ℂ) = if k.val = c then -1 else 0 := by
    split_ifs <;> simp
  rw [h1]
  by_cases hka : k = a
  · subst hka
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    by_cases hk : k.val = c <;> simp [hk]
  · rw [Finset.sum_eq_zero (fun b _ => by simp [hka])]
    by_cases hk : k.val = c <;> by_cases ha : a.val = c <;> simp [hk, ha]
    exact hka (val_eq_of k a c hk ha)

omit [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)] [DecidableEq (Index N n)]
  [TheoryLayer.LieAlgebra.Claims] in
theorem one_le_val (i : Index N n) : (1 : N.Z) ≤ i.val := i.mem.1

omit [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)] [DecidableEq (Index N n)]
  [TheoryLayer.LieAlgebra.Claims] in
theorem val_le (i : Index N n) : i.val ≤ n := i.mem.2

/-- The raising operators kill `e_1` in `g ↦ g`. -/
theorem raising_std (i j : Index N n) (hij : i.val < j.val) :
    apply (complexDerivative (fun g : Un N n => g.val) isRep_std (elementary i j)) (basis 1) = zero N := by
  refine raising_of _ isRep_std _ i j ?_
  rw [dC_std, toVec_basis]
  have hj : ¬ j.val = 1 := fun h => by have := one_le_val i; rw [h] at hij; exact absurd hij (not_lt.2 this)
  funext a
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : j = b
  · subst hb; simp [hj]
  · simp [hb]

/-- The raising operators kill `e_n` in `g ↦ ḡ`. -/
theorem raising_dual (i j : Index N n) (hij : i.val < j.val) :
    apply (complexDerivative (fun g : Un N n => fun a b => conj (g.val a b)) isRep_dual (elementary i j))
      (basis n) = zero N := by
  refine raising_of _ isRep_dual _ i j ?_
  rw [dC_dual, toVec_basis]
  have hi : ¬ i.val = n := fun h => by have := val_le j; rw [h] at hij; exact absurd hij (not_lt.2 this)
  funext a
  simp only [Matrix.transpose_single, Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : i = b
  · subst hb; simp [hi]
  · simp [hb]

end Weights

end TheoryLayer.Proofs.Examples.HighestWeight

namespace TheoryLayer.Proofs.Examples.HighestWeight

open TheoryLayer.Numbers (NumberSystem)
open TheoryLayer.Sets (Elem Interval)
open TheoryLayer.LinearAlgebra (apply)
open TheoryLayer.UnitaryGroup (conj U)
open TheoryLayer.Representations (zero)
open TheoryLayer.LieAlgebra (complexDerivative)
open TheoryLayer.HighestWeight (Index Un elementary IsHighestWeightVector)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra (finite_of_finite)
open TheoryLayer.Proofs.LieAlgebra (repMatrix dC)
open TheoryLayer.Proofs.HighestWeight (E toVec raising_C)
open scoped Matrix

section Final

variable [TheoryLayer.LieAlgebra.Claims]

/-- The index `1` of `{1, …, n}`, for `n ≥ 1`. -/
def idxOne {N : NumberSystem} {n : N.Z} (h : 0 < n) : Index N n := ⟨1, Or.inr rfl, one_le_of_pos n h⟩

/-- The index `n` of `{1, …, n}`, for `n ≥ 1`. -/
def idxLast {N : NumberSystem} {n : N.Z} (h : 0 < n) : Index N n := ⟨n, one_le_of_pos n h, Or.inr rfl⟩

theorem basis_ne_zero {N : NumberSystem} {n : N.Z} (i : Index N n) :
    ¬ basis (n := n) i.val = zero N := by
  intro h
  have h1 := congrFun h i
  simp only [basis, ite_true] at h1
  exact (TheoryLayer.Fields.Field.isField (K := N.C)).zero_ne_one h1.symm

theorem standardRepresentation : TheoryLayer.HighestWeight.StandardRepresentation := by
  intro N n _ hn
  have := finite_of_finite (Index N n)
  let _ : Fintype (Index N n) := Fintype.ofFinite _
  classical
  let _ : Nonempty (Index N n) := ⟨idxOne hn⟩
  refine ⟨isRep_std, irreducible_std, basis 1, basis_ne_zero (idxOne hn), weight_std 1,
    fun i j hij => raising_std i j hij⟩

theorem dualStandardRepresentation : TheoryLayer.HighestWeight.DualStandardRepresentation := by
  intro N n _ hn
  have := finite_of_finite (Index N n)
  let _ : Fintype (Index N n) := Fintype.ofFinite _
  classical
  let _ : Nonempty (Index N n) := ⟨idxOne hn⟩
  refine ⟨isRep_dual, irreducible_dual, basis n, basis_ne_zero (idxLast hn), weight_dual n,
    fun i j hij => raising_dual i j hij⟩

theorem lastVectorNotHighest : TheoryLayer.HighestWeight.LastVectorNotHighest := by
  intro N n _ hn hρ
  have := finite_of_finite (Index N n)
  let _ : Fintype (Index N n) := Fintype.ofFinite _
  classical
  have hn0 : (0 : N.Z) < n := lt_trans zero_lt_one hn
  refine ⟨weight_std n, fun w ⟨_, _, hr⟩ => ?_⟩
  have h := raising_C _ hρ _ (idxOne hn0) (idxLast hn0) (hr _ _ hn)
  rw [dC_std] at h
  change E _ _ *ᵥ toVec (basis (n := n) n) = 0 at h
  rw [toVec_basis] at h
  have h1 := congrFun h (idxOne hn0)
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single (idxLast hn0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at h1
  simp [idxLast] at h1

/-- **The examples of the book `HighestWeight` hold**, for every proof of the claims of `LieAlgebra`. -/
theorem examples : TheoryLayer.HighestWeight.Examples where
  standardRepresentation := standardRepresentation
  dualStandardRepresentation := dualStandardRepresentation
  lastVectorNotHighest := lastVectorNotHighest

end Final

end TheoryLayer.Proofs.Examples.HighestWeight
