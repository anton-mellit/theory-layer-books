import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Glue
import TheoryLayer.Proofs.DiscreteSeries.Coefficient
import TheoryLayer.Proofs.HighestWeight

/-!
# The Schur model of an irreducible representation with a dominant highest weight

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. Let `ρ'` be an irreducible
representation of `U(m)` with a highest weight vector of dominant weight `w`. By uniqueness (the claim
`HighestWeightUnique`), `ρ'` is isomorphic to the twisted Schur matrices `S = weylMat κ E` of the proof of the book
`HighestWeight`. `exists_model` gives, in terms of Mathlib's matrices: an invertible `T` with `ρ'(M) T = T S(M)` on
the unitary matrices; a coefficient `ℓ(S(M) u)` equal to the product of principal minors `m_w(M)`; and the
irreducibility of `S` on the unitary matrices.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Model

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.Representations (IsIrreducible IsIntertwiner AreIsomorphic)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix repMatrix repMatrix_val repMatrix_toU toU
  toMatrix_toU IsContRep unitarySet)
open TheoryLayer.Proofs.HighestWeight (rep toMatrix_rep rep_isRepresentation rep_irreducible weylMat weylMat_mul
  weylMat_one weylMat_irreducible part multOf sum_multOf part_eq exists_highest_index isWeightVector_highest
  complexDerivative_highest exists_orderEquiv)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open Matrix

set_option linter.unusedSectionVars false

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {m : N.Z} [TheoryLayer.Sets.Finite (Index N m)]

/-- **The Schur model of a dominant weight**: `w_a = E + part(e a)` for an order-preserving numbering `e`, and the
representation `rep N κ E` is irreducible with a highest weight vector of weight `w`. -/
theorem exists_schur (w : Weight N m) (hw : IsDominant w) :
    ∃ (κ : Unit → ℕ → ℕ) (E : ℤ) (e : Index N m ≃ Fin (Fintype.card (Index N m))),
      (∀ a, intEquiv N.Z (w a) = E + (part (Index N m) κ (e a) : ℤ)) ∧
      IsIrreducible N (fun g : Un N m => rep N κ E g.val) ∧
      HasHighestWeight (fun g : Un N m => rep N κ E g.val) (rep_isRepresentation N κ E) w := by
  obtain ⟨e, he⟩ := exists_orderEquiv N m
  let c := Fintype.card (Index N m)
  let F : ℕ → ℤ := fun x => if h : x < c then intEquiv N.Z (w (e.symm ⟨x, h⟩)) else 0
  have hF : ∀ x, x + 1 < c → F (x + 1) ≤ F x := by
    intro x hx
    have hx' : x < c := by omega
    simp only [F, hx, hx', ↓reduceDIte]
    have h1 : (e.symm ⟨x, hx'⟩).val < (e.symm ⟨x + 1, hx⟩).val := by
      rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Fin.mk_lt_mk.2 (Nat.lt_succ_self x)
    have h2 : w (e.symm ⟨x + 1, hx⟩) ≤ w (e.symm ⟨x, hx'⟩) := hw _ _ h1
    exact (map_le_map_iff (intEquiv N.Z)).2 h2
  let κ := multOf c F
  let E := F (c - 1)
  have hw' : ∀ a, w a = (intEquiv N.Z).symm (E + (part (Index N m) κ (e a) : ℤ)) := by
    intro a
    have hlt : (e a : ℕ) < c := (e a).isLt
    have h1 := sum_multOf c F hF (c - 1 - e a) (e a) (by omega)
    rw [← part_eq] at h1
    have h2 : F (e a) = intEquiv N.Z (w a) := by simp [F, hlt]
    rw [← h1, h2, OrderRingIso.symm_apply_apply]
  obtain ⟨l, hl⟩ := exists_highest_index κ e
  refine ⟨κ, E, e, fun a => by rw [hw' a, OrderRingIso.apply_symm_apply], rep_irreducible N κ E,
    Pi.single l 1, ?_, isWeightVector_highest κ E e w hw' l hl,
    fun i j hij => complexDerivative_highest κ E e he l hl i j hij⟩
  intro h
  have h1 := congrFun h l
  rw [Pi.single_eq_same] at h1
  exact (TheoryLayer.Fields.Field.isField (K := N.C)).zero_ne_one h1.symm


/-- **The Schur model of an irreducible representation with a dominant highest weight**, in Mathlib's terms. -/
theorem exists_model {J : Type} [TheoryLayer.Sets.Finite J] (ρ' : Un N m → J → J → N.C)
    (hρ' : IsRepresentationOfUn ρ') (hirr : IsIrreducible N ρ') (w : Weight N m) (hw : IsDominant w)
    (hhw : HasHighestWeight ρ' hρ' w) :
    ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (S : Matrix (Index N m) (Index N m) ℂ → Matrix d d ℂ)
      (T : Matrix J d ℂ) (T' : Matrix d J ℂ) (ℓ u : d → ℂ),
      T' * T = 1 ∧ T * T' = 1 ∧ (∀ M ∈ unitarySet (Index N m), repMatrix ρ' M * T = T * S M) ∧
      (∀ M M', S (M * M') = S M * S M') ∧ S 1 = 1 ∧
      (∀ M : Matrix (Index N m) (Index N m) ℂ, M.det ≠ 0 →
        ℓ ⬝ᵥ (S M *ᵥ u) = weightMinors (fun a => intEquiv N.Z (w a)) M) ∧ ℓ ≠ 0 ∧ u ≠ 0 ∧
      (∀ V : Submodule ℂ (d → ℂ), (∀ M ∈ unitarySet (Index N m), ∀ v ∈ V, S M *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) := by
  obtain ⟨κ, E, e, hwE, hirrS, hhwS⟩ := exists_schur w hw
  obtain ⟨A', ⟨B', hAB⟩, hint⟩ := (inferInstance : TheoryLayer.HighestWeight.Claims).highestWeightUnique N m
    (TheoryLayer.Proofs.HighestWeight.Idx (Index N m) κ) J (fun g => rep N κ E g.val) ρ'
    (rep_isRepresentation N κ E) hρ' w hirrS hhwS hirr hhw
  obtain ⟨ℓ, u, hcoef⟩ := TheoryLayer.Proofs.DiscreteSeries.Coefficient.exists_coeff_weylMat κ E e
  have hcoef' : ∀ M : Matrix (Index N m) (Index N m) ℂ, M.det ≠ 0 →
      ℓ ⬝ᵥ (weylMat κ E M *ᵥ u) = weightMinors (fun a => intEquiv N.Z (w a)) M := by
    intro M hM
    rw [hcoef M hM]
    congr 1
    funext a
    rw [hwE a]
  have h1 : ℓ ⬝ᵥ u = 1 := by
    have := hcoef' 1 (by simp)
    rwa [weylMat_one, one_mulVec, weightMinors_one] at this
  rw [isInverse_iff] at hAB
  refine ⟨TheoryLayer.Proofs.HighestWeight.Idx (Index N m) κ, inferInstance, inferInstance, weylMat κ E,
    (Matrix.of A').map (complexHom N), (Matrix.of B').map (complexHom N), ℓ, u, ?_, ?_, ?_, weylMat_mul κ E,
    weylMat_one κ E, hcoef', ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hAB.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, hAB.1, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro M hM
    have h := hint (toU N hM)
    rw [product_eq, product_eq] at h
    have h2 := congrArg (fun X : Matrix J (TheoryLayer.Proofs.HighestWeight.Idx (Index N m) κ) N.C =>
      X.map (complexHom N)) h
    simp only [Matrix.map_mul] at h2
    have e1 : (Matrix.of fun i j => rep N κ E (toU N hM).val i j).map (complexHom N) = weylMat κ E M := by
      have := toMatrix_rep N κ E (toU N hM).val
      rw [toMatrix_toU] at this
      rw [← this]; rfl
    have e2 : (Matrix.of fun i j => ρ' (toU N hM) i j).map (complexHom N) = repMatrix ρ' M := by
      rw [repMatrix_toU]; rfl
    rw [e1, e2] at h2
    exact h2.symm
  · intro h0; rw [h0, zero_dotProduct] at h1; exact zero_ne_one h1
  · intro h0; rw [h0, dotProduct_zero] at h1; exact zero_ne_one h1
  · intro V hV
    refine weylMat_irreducible κ E V fun M hM v hv => hV M ?_ v hv
    show star M * M = 1
    rw [Matrix.star_eq_conjTranspose]
    exact hM

end TheoryLayer.Proofs.DiscreteSeries.Model
