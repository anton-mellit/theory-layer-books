import Mathlib
import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Proofs.LieAlgebra
import TheoryLayer.Proofs.Calculus
import TheoryLayer.Proofs.FunctionsOnGroups.Derivative
import TheoryLayer.Proofs.FunctionsOnGroups.Haar
import TheoryLayer.Proofs.FunctionsOnGroups.HaarUnique
import TheoryLayer.Proofs.FunctionsOnGroups.Integral

/-!
# Proofs for the book `TheoryLayer.Books.FunctionsOnGroups`

Untrusted proof code. The book assumes the claims of the book `LieAlgebra`; the assumption is provided from their
proofs (`assumeLieAlgebra`, a scoped instance, in the helper `FunctionsOnGroups/Derivative.lean`).

* **The complexified right derivative.** Existence: `Z = A + i B` (first part of `IsRealForm`), and a smooth function
  is of class `C¹` (`k = 0 + 1`), so its right derivatives at `A` and `B` exist. Uniqueness: the book's derivative of a
  curve at `0` is unique (`hasVectorDerivativeAtZero_unique`, through Mathlib's `HasDerivAt`), and the decomposition is
  unique (`decompose_unique`): the second part of `IsRealForm` is applied to `A − A'` and `B − B'`. This needs the Lie
  algebra `{X | exp(t X) ∈ G for all t}` to be closed under negation (`lieAlgebra_neg_mem`) and addition. Addition
  is proved for closed groups, which is what the claim assumes, by the Lie product formula
  (`lieAlgebra_add_mem_of_isClosed`).
* **The Haar integral** (helper `FunctionsOnGroups/Haar.lean`): a closed group of matrices is a locally compact
  Hausdorff topological group of Mathlib, and the Haar integral is the integral for Mathlib's Haar measure.
* **The integral of a continuous function is unique** (helper `FunctionsOnGroups/Integral.lean`): the difference of
  two approximations is bounded in `L¹` by splitting it below the two (continuous) errors.
-/

namespace TheoryLayer.Proofs.FunctionsOnGroups

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LieAlgebra (imag add smul neg lieAlgebra)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup zeroMatrix IsRealForm IsRightDerivative IsSmooth
  IsComplexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (toMatrix toMatrix_injective)
open TheoryLayer.Proofs.LieAlgebra (toMatrix_add toMatrix_smul toMatrix_neg complexHom_imag)
open scoped _root_.Topology

/-! ## The decomposition `Z = A + i B` -/

section Decomposition

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}

/-- **The decomposition `Z = A + i B` of a real form is unique**, if the Lie algebra is closed under addition. -/
theorem decompose_unique (hR : IsRealForm G)
    (hadd : ∀ X Y, lieAlgebra G X → lieAlgebra G Y → lieAlgebra G (add X Y))
    {A B A' B' : I → I → N.C} (hA : lieAlgebra G A) (hB : lieAlgebra G B) (hA' : lieAlgebra G A')
    (hB' : lieAlgebra G B') (h : add A (smul (imag N) B) = add A' (smul (imag N) B')) : A = A' ∧ B = B' := by
  have hDA := hadd _ _ hA (lieAlgebra_neg_mem hA')
  have hDB := hadd _ _ hB (lieAlgebra_neg_mem hB')
  have h' := congrArg (toMatrix N) h
  rw [toMatrix_add, toMatrix_add, toMatrix_smul, toMatrix_smul, complexHom_imag] at h'
  have h0 : add (add A (neg A')) (smul (imag N) (add B (neg B'))) = zeroMatrix N I := by
    apply toMatrix_injective N
    simp only [toMatrix_add, toMatrix_smul, toMatrix_neg, complexHom_imag, toMatrix_zeroMatrix, smul_add,
      smul_neg]
    rw [← sub_eq_zero] at h'
    rw [← h']
    abel
  obtain ⟨h1, h2⟩ := hR.2 _ _ hDA hDB h0
  have e1 := congrArg (toMatrix N) h1
  have e2 := congrArg (toMatrix N) h2
  rw [toMatrix_add, toMatrix_neg, toMatrix_zeroMatrix, ← sub_eq_add_neg, sub_eq_zero] at e1 e2
  exact ⟨toMatrix_injective N e1, toMatrix_injective N e2⟩

/-- **The complexified right derivative exists and is unique**, if the Lie algebra is closed under addition. -/
theorem existsUnique_complexRightDerivative_of_add {J : Type} (hG : IsMatrixGroup G) (hR : IsRealForm G)
    (hadd : ∀ X Y, lieAlgebra G X → lieAlgebra G Y → lieAlgebra G (add X Y))
    (f : Elem G → J → N.C) (hf : IsSmooth hG f) (Z : I → I → N.C) :
    TheoryLayer.Logic.ExistsUnique fun F => IsComplexRightDerivative hG f Z F := by
  obtain ⟨A, B, hA, hB, hZ⟩ := hR.1 Z
  have h0 : TheoryLayer.Numbers.Order.lt (Arithmetic.zero : N.Z) Arithmetic.zero ∨
      (Arithmetic.zero : N.Z) = Arithmetic.zero := Or.inr rfl
  have h1 : TheoryLayer.Numbers.Order.lt (Arithmetic.zero : N.Z) (Arithmetic.add Arithmetic.zero Arithmetic.one) ∨
      (Arithmetic.zero : N.Z) = Arithmetic.add Arithmetic.zero Arithmetic.one := by
    refine (le_def _ _).2 ?_
    show (0 : N.Z) ≤ 0 + 1
    rw [zero_add]
    exact zero_le_one
  obtain ⟨C, hC, hfC⟩ := hf _ h1
  have hder := (hC.2 Arithmetic.zero h0 f).1 hfC
  obtain ⟨FA, hFA, -⟩ := hder A hA
  obtain ⟨FB, hFB, -⟩ := hder B hB
  refine ⟨fun g a => Arithmetic.add (FA g a) (Arithmetic.mul (imag N) (FB g a)),
    ⟨A, hA, B, hB, FA, FB, hZ, hFA, hFB, rfl⟩, ?_⟩
  rintro F ⟨A', hA', B', hB', FA', FB', hZ', hFA', hFB', rfl⟩
  obtain ⟨rfl, rfl⟩ := decompose_unique hR hadd hA' hB' hA hB (hZ'.symm.trans hZ)
  rw [IsRightDerivative.unique hG hFA' hFA, IsRightDerivative.unique hG hFB' hFB]

/-- **The complexified right derivative on a closed real form exists and is unique** -/
theorem existsUnique_complexRightDerivative_of_isClosed {J : Type} (hG : IsMatrixGroup G)
    (hc : IsClosedMatrix G) (hR : IsRealForm G) (f : Elem G → J → N.C) (hf : IsSmooth hG f) (Z : I → I → N.C) :
    TheoryLayer.Logic.ExistsUnique fun F => IsComplexRightDerivative hG f Z F :=
  existsUnique_complexRightDerivative_of_add hG hR
    (fun _ _ hX hY => lieAlgebra_add_mem_of_isClosed hG hc hX hY) f hf Z

end Decomposition

/-! ## The claims -/

theorem complexRightDerivativeExistsUnique : TheoryLayer.FunctionsOnGroups.ComplexRightDerivativeExistsUnique := by
  intro N I _ J G hG hc hR f hf Z
  exact existsUnique_complexRightDerivative_of_isClosed hG hc hR f hf Z

theorem haarIntegralExists : TheoryLayer.FunctionsOnGroups.HaarIntegralExists := by
  intro N I _ G hG hc
  exact exists_isHaarIntegral hG hc

/-- **The claims of the book `TheoryLayer.Books.FunctionsOnGroups`**, under its assumption (the claims of the book
`LieAlgebra`). -/
theorem claims : TheoryLayer.FunctionsOnGroups.Claims :=
  { assumeLieAlgebra, TheoryLayer.Proofs.Calculus.claims with
    complexRightDerivativeExistsUnique := complexRightDerivativeExistsUnique
    haarIntegralExists := haarIntegralExists
    haarIntegralUnique := haarIntegralUnique
    integralAtMostOne := integralAtMostOne }

end TheoryLayer.Proofs.FunctionsOnGroups
