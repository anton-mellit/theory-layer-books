import Mathlib
import TheoryLayer.Proofs.Logic
import TheoryLayer.Books.UnitaryGroup
import TheoryLayer.Proofs.UnitaryGroup1
import TheoryLayer.Proofs.Topology2

/-!
# Proofs for the book `TheoryLayer.Books.UnitaryGroup`

Untrusted proof code. The book assumes the claims of the books `Fields`, `Topology` and `UnitaryGroup`; the
assumptions are provided from their proofs (scoped instances). The book's complex numbers are mapped to Mathlib's by
the ring isomorphism `complexHom`, and the book's unitary matrices to Mathlib's matrices by `toMatrix`. The topology
of the book's `U(I)` is induced by this map (`toMathlib_unitarySpace`), and its image is Mathlib's unitary group
(`range_toMatrix`), which is closed and bounded. The claims follow from Mathlib.
-/

noncomputable section

namespace TheoryLayer.Proofs.UnitaryGroup2

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.UnitaryGroup (conj adjoint unitary torus)
open TheoryLayer.UnitaryGroup (U unitaryGroup matrixSpace unitarySpace torusIn)
open TheoryLayer.Topology (subsetSpace functionSpace pairSpace complexSpace)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup1
open TheoryLayer.Proofs.Topology1 (toMathlib continuous_iff isHausdorff_iff isCompact_iff)
open TheoryLayer.Proofs.Topology2
open scoped TheoryLayer.Proofs.Topology2

/-- The claims of `UnitaryGroup` hold. -/
scoped instance assumeUnitaryGroup1 : TheoryLayer.UnitaryGroup.Claims1 :=
  TheoryLayer.Proofs.UnitaryGroup1.claims

/-! ## The book's complex numbers and Mathlib's -/

section Complex

variable (N : NumberSystem)

/-- The map `complexMap` from the book's complex numbers to Mathlib's, as a ring homomorphism. -/
noncomputable def complexHom : N.C →+* ℂ where
  toFun := complexMap N.R
  map_one' := by
    apply Complex.ext
    · show realEquiv N.R (Arithmetic.one : N.C).re = 1
      rw [re_one, map_one]
    · show realEquiv N.R (Arithmetic.one : N.C).im = 0
      rw [im_one, map_zero]
  map_mul' z w := by
    apply Complex.ext
    · show realEquiv N.R (Arithmetic.mul z w).re = _
      rw [re_mul]; simp [complexMap]
    · show realEquiv N.R (Arithmetic.mul z w).im = _
      rw [im_mul]; simp [complexMap]
  map_zero' := by
    apply Complex.ext
    · show realEquiv N.R (Arithmetic.zero : N.C).re = 0
      rw [re_zero, map_zero]
    · show realEquiv N.R (Arithmetic.zero : N.C).im = 0
      rw [im_zero, map_zero]
  map_add' z w := by
    apply Complex.ext
    · show realEquiv N.R (Arithmetic.add z w).re = _
      rw [re_add]; simp [complexMap]
    · show realEquiv N.R (Arithmetic.add z w).im = _
      rw [im_add]; simp [complexMap]

theorem complexHom_apply (z : N.C) : complexHom N z = complexMap N.R z := rfl

/-- `complexHom` maps the book's conjugation to complex conjugation. -/
theorem complexHom_conj (z : N.C) : complexHom N (conj z) = star (complexHom N z) := by
  apply Complex.ext
  · rfl
  · show realEquiv N.R (-z.im) = -(realEquiv N.R z.im)
    rw [map_neg]

theorem complexHom_injective : Function.Injective (complexHom N) := complexMap_injective N.R

theorem complexHom_surjective : Function.Surjective (complexHom N) := complexMap_surjective N.R

end Complex

/-! ## The book's matrices and Mathlib's -/

section Matrices

variable (N : NumberSystem) {I : Type}

/-- A matrix over the book's complex numbers as a matrix of Mathlib over `ℂ`. -/
noncomputable def toMatrix (A : I → I → N.C) : _root_.Matrix I I ℂ := Matrix.of fun i j => complexHom N (A i j)

theorem toMatrix_apply (A : I → I → N.C) (i j : I) : toMatrix N A i j = complexHom N (A i j) := rfl

theorem toMatrix_injective : Function.Injective (toMatrix N (I := I)) := fun A B h => by
  funext i j
  exact complexHom_injective N (congrFun (congrFun h i) j)

theorem toMatrix_surjective : Function.Surjective (toMatrix N (I := I)) := fun M =>
  ⟨fun i j => Classical.choose (complexHom_surjective N (M i j)), by
    ext i j
    exact Classical.choose_spec (complexHom_surjective N (M i j))⟩

theorem toMatrix_product [TheoryLayer.Sets.Finite I] [Fintype I] (A B : I → I → N.C) :
    toMatrix N (product A B) = toMatrix N A * toMatrix N B := by
  ext i j
  rw [toMatrix_apply, product_apply, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]; rfl

theorem toMatrix_adjoint (A : I → I → N.C) : toMatrix N (adjoint A) = star (toMatrix N A) := by
  ext i j
  rw [Matrix.star_apply]
  exact complexHom_conj N (A j i)

theorem toMatrix_identity [DecidableEq I] : toMatrix N (identity I) = 1 := by
  ext i j
  rw [toMatrix_apply, identity_eq, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

/-- The book's unitary matrices are Mathlib's. -/
theorem unitary_iff_toMatrix [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] (g : I → I → N.C) :
    unitary N I g ↔ star (toMatrix N g) * toMatrix N g = 1 := by
  rw [← toMatrix_adjoint, ← toMatrix_product, ← toMatrix_identity N]
  exact ⟨fun h => congrArg _ h, fun h => toMatrix_injective N h⟩

end Matrices

/-! ## The group `U(I)` -/

section Group

variable (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I]

/-- The book's group structure on `U(I)` is the explicit one: the inverse is the adjoint. -/
theorem unitaryGroup_eq :
    unitaryGroup N I = groupOf (unitary N I) unitary_identity unitary_product
      (fun g => ⟨adjoint g.val, unitary_adjoint g.val g.mem⟩)
      (fun g => ⟨g.mem, unitary_mul_adjoint g.val g.mem⟩) :=
  (TheoryLayer.Proofs.Logic.eq_the (assumeUnitaryGroup1.unitaryGroupExistsUnique N I) _ (fun _ _ => rfl)).symm

variable {N I}

theorem mul_val (g h : U N I) : ((unitaryGroup N I).mul g h).val = product g.val h.val := by
  rw [unitaryGroup_eq]; rfl

theorem inv_val (g : U N I) : ((unitaryGroup N I).inv g).val = adjoint g.val := by
  rw [unitaryGroup_eq]; rfl

theorem one_val : ((unitaryGroup N I).one).val = identity I := by
  rw [unitaryGroup_eq]; rfl

end Group

/-! ## The topology of `U(I)` -/

section Topology

variable (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I]

/-- The map from the book's `U(I)` to Mathlib's matrices. -/
noncomputable def unitaryMap (g : U N I) : _root_.Matrix I I ℂ := toMatrix N g.val

theorem unitaryMap_injective : Function.Injective (unitaryMap N I) := fun _ _ h =>
  Elem.ext' (toMatrix_injective N h)

/-- **The topology of the book's `U(I)` is induced from Mathlib's matrices.** -/
theorem toMathlib_unitarySpace :
    @toMathlib (U N I) (unitarySpace N I) =
      TopologicalSpace.induced (unitaryMap N I) (inferInstance : _root_.TopologicalSpace (_root_.Matrix I I ℂ)) := by
  show @toMathlib _ (@subsetSpace _ _ (matrixSpace N I) (unitary N I)) = _
  rw [@toMathlib_subsetSpace _ (matrixSpace N I)]
  show TopologicalSpace.induced Elem.val
    (@toMathlib _ (@functionSpace _ I (I → N.C) (@functionSpace _ I N.C (complexSpace N)))) = _
  rw [@toMathlib_functionSpace I (I → N.C) (@functionSpace _ I N.C (complexSpace N)),
    @toMathlib_functionSpace I N.C (complexSpace N), toMathlib_complexSpace]
  let τ : _root_.TopologicalSpace N.C := TopologicalSpace.induced (complexMap N.R) inferInstance
  have hφ : Topology.IsInducing (complexMap N.R) := ⟨rfl⟩
  have h := (Topology.IsInducing.piMap fun _ : I => Topology.IsInducing.piMap fun _ : I => hφ).eq_induced
  rw [h, induced_compose]
  rfl

theorem range_unitaryMap [Fintype I] [DecidableEq I] :
    Set.range (unitaryMap N I) = {M : _root_.Matrix I I ℂ | star M * M = 1} := by
  ext M
  constructor
  · rintro ⟨g, rfl⟩
    exact (unitary_iff_toMatrix N g.val).1 g.mem
  · intro hM
    obtain ⟨A, rfl⟩ := toMatrix_surjective N M
    exact ⟨⟨A, (unitary_iff_toMatrix N A).2 hM⟩, rfl⟩

omit [TheoryLayer.Sets.Finite I] in
theorem isCompact_unitary [Fintype I] [DecidableEq I] :
    _root_.IsCompact {M : _root_.Matrix I I ℂ | star M * M = 1} := by
  have hclosed : _root_.IsClosed {M : _root_.Matrix I I ℂ | star M * M = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hK : _root_.IsCompact (Set.univ.pi fun _ : I => Set.univ.pi fun _ : I => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset hclosed fun M hM i _ j _ => ?_
  have hM' : M ∈ Matrix.unitaryGroup I ℂ := Matrix.mem_unitaryGroup_iff'.2 hM
  exact mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hM' i j)

end Topology

/-! ## The claims -/

theorem unitaryTopologicalGroup (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] :
    TheoryLayer.UnitaryGroup.UnitaryTopologicalGroup N I := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  constructor
  · show @TheoryLayer.Topology.Continuous (Pair (U N I) (U N I)) (U N I)
      (@pairSpace _ _ _ (unitarySpace N I) (unitarySpace N I)) (unitarySpace N I)
      (fun p => (unitaryGroup N I).mul p.fst p.snd)
    rw [@continuous_iff _ _ (@pairSpace _ _ _ (unitarySpace N I) (unitarySpace N I)) (unitarySpace N I),
      @toMathlib_pairSpace_prod _ _ (unitarySpace N I) (unitarySpace N I), toMathlib_unitarySpace,
      continuous_induced_rng]
    let τ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
    let σ : _root_.TopologicalSpace (Pair (U N I) (U N I)) :=
      TopologicalSpace.induced (fun p : Pair (U N I) (U N I) => (p.fst, p.snd)) inferInstance
    have hΦ : _root_.Continuous (unitaryMap N I) := continuous_induced_dom
    have hp : _root_.Continuous (fun p : Pair (U N I) (U N I) => (p.fst, p.snd)) := continuous_induced_dom
    have he : (unitaryMap N I ∘ fun p : Pair (U N I) (U N I) => (unitaryGroup N I).mul p.fst p.snd) =
        fun p => unitaryMap N I p.fst * unitaryMap N I p.snd := by
      funext p
      show toMatrix N ((unitaryGroup N I).mul p.fst p.snd).val = _
      rw [mul_val, toMatrix_product]; rfl
    rw [he]
    exact (hΦ.comp (continuous_fst.comp hp)).mul (hΦ.comp (continuous_snd.comp hp))
  · show @TheoryLayer.Topology.Continuous (U N I) (U N I) (unitarySpace N I) (unitarySpace N I)
      (fun g => (unitaryGroup N I).inv g)
    rw [@continuous_iff _ _ (unitarySpace N I) (unitarySpace N I), toMathlib_unitarySpace, continuous_induced_rng]
    let τ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
    have hΦ : _root_.Continuous (unitaryMap N I) := continuous_induced_dom
    have he : (unitaryMap N I ∘ fun g : U N I => (unitaryGroup N I).inv g) = fun g => star (unitaryMap N I g) := by
      funext g
      show toMatrix N ((unitaryGroup N I).inv g).val = _
      rw [inv_val, toMatrix_adjoint]; rfl
    rw [he]
    exact hΦ.star

theorem unitaryCompact (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] :
    TheoryLayer.UnitaryGroup.UnitaryCompact N I := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  show @TheoryLayer.Topology.IsCompact (U N I) (unitarySpace N I)
  rw [@isCompact_iff _ (unitarySpace N I), toMathlib_unitarySpace]
  let τ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
  have hΦ : Topology.IsInducing (unitaryMap N I) := ⟨rfl⟩
  rw [← isCompact_univ_iff, hΦ.isCompact_iff, Set.image_univ, range_unitaryMap]
  exact isCompact_unitary I

theorem unitaryHausdorff (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] :
    TheoryLayer.UnitaryGroup.UnitaryHausdorff N I := by
  show @TheoryLayer.Topology.IsHausdorff (U N I) (unitarySpace N I)
  rw [@isHausdorff_iff _ (unitarySpace N I), toMathlib_unitarySpace]
  let τ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
  exact T2Space.of_injective_continuous (unitaryMap_injective N I) continuous_induced_dom

theorem torusSubgroup (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] :
    TheoryLayer.UnitaryGroup.TorusSubgroup N I := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  refine @TheoryLayer.Groups.IsSubgroup.mk (U N I) (unitaryGroup N I) (torusIn N I) ?_ ?_ ?_
  · refine ⟨((unitaryGroup N I).one).mem, fun i j hij => ?_⟩
    rw [one_val, identity_eq]
    exact ite_eq_right hij
  · intro g h hg hh
    refine ⟨((unitaryGroup N I).mul g h).mem, fun i j hij => ?_⟩
    rw [mul_val, product_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik
      have h0 : h.val i j = 0 := hh.2 i j hij
      rw [h0, mul_zero]
    · have h0 : g.val i k = 0 := hg.2 i k hik
      rw [h0, zero_mul]
  · intro g hg
    refine ⟨((unitaryGroup N I).inv g).mem, fun i j hij => ?_⟩
    rw [inv_val, adjoint_apply]
    have h0 : g.val j i = 0 := hg.2 j i fun e => hij e.symm
    rw [h0]
    exact conj_zero

/-- The claims of the book `TheoryLayer.Books.UnitaryGroup`, under its assumptions (the claims of the books `Fields`,
`Topology` and `UnitaryGroup`). -/
theorem claims : TheoryLayer.UnitaryGroup.Claims where
  unitaryGroup1 := assumeUnitaryGroup1
  topology := TheoryLayer.Proofs.Topology2.claims
  unitaryTopologicalGroup := unitaryTopologicalGroup
  unitaryCompact := unitaryCompact
  unitaryHausdorff := unitaryHausdorff
  torusSubgroup := torusSubgroup

end TheoryLayer.Proofs.UnitaryGroup2
