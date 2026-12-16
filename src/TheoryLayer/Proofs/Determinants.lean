import Mathlib
import TheoryLayer.Books.Determinants
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.LinearAlgebra

/-!
# Proofs for the book `TheoryLayer.Books.Determinants`

Untrusted proof code. The book assumes the claims of the book `LinearAlgebra`; they are provided from their proofs.
A field of the book is a commutative ring of Mathlib with the same operations (the scoped instance
`TheoryLayer.Proofs.Fields.commRingOfField`), and the book's matrices `I → I → K` are Mathlib's matrices
`Matrix.of A`.

* Existence: Mathlib's `Matrix.det` is linear in each column (`Matrix.det_updateCol_add`,
  `Matrix.det_updateCol_smul`), vanishes on matrices with two equal columns (`Matrix.det_zero_of_column_eq`), and
  `det 1 = 1`.
* Uniqueness: a determinant of the book, as a function of the columns, is an alternating multilinear map
  (`toAlternatingMap`), hence a multiple of the determinant in the standard basis
  (`AlternatingMap.eq_smul_basis_det`); the factor is its value at the identity matrix, `1`.

**Bridges**: `det_eq` (the book's `det A` is `Matrix.det (Matrix.of A)`) and `minor_eq` (the book's minor at `ρ` is
the determinant of the submatrix `(Matrix.of A).submatrix ρ id`).
-/

namespace TheoryLayer.Proofs.Determinants

open TheoryLayer.Numbers (Arithmetic)
open TheoryLayer.Logic (the)
open TheoryLayer.Proofs.Logic (the_spec eq_the)
open TheoryLayer.LinearAlgebra (identity)
open TheoryLayer.Determinants (replaceColumn IsDeterminant)
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra

section

variable {K : Type} [TheoryLayer.Fields.Field K] {I : Type}

omit [TheoryLayer.Fields.Field K] in
/-- The book's `replaceColumn` is Mathlib's `Matrix.updateCol`. -/
theorem of_replaceColumn [DecidableEq I] (A : I → I → K) (j : I) (u : I → K) :
    Matrix.of (replaceColumn A j u) = Matrix.updateCol (Matrix.of A) j u := by
  funext a b
  by_cases h : b = j
  · subst h; simp [replaceColumn]
  · simp [replaceColumn, h]

/-- **Mathlib's determinant is a determinant of the book.** -/
theorem isDeterminant_det [Fintype I] [DecidableEq I] :
    IsDeterminant K I fun A => Matrix.det (Matrix.of A) := by
  refine ⟨fun A j u w c => ?_, fun A j j' hjj' h => ?_, ?_⟩
  · show Matrix.det (Matrix.of (replaceColumn A j fun a => u a + c * w a)) =
      Matrix.det (Matrix.of (replaceColumn A j u)) + c * Matrix.det (Matrix.of (replaceColumn A j w))
    rw [of_replaceColumn, of_replaceColumn, of_replaceColumn,
      show (fun a => u a + c * w a) = u + c • w from funext fun a => rfl,
      Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  · exact Matrix.det_zero_of_column_eq hjj' h
  · show Matrix.det (Matrix.of (identity I)) = 1
    rw [show Matrix.of (identity I) = (1 : Matrix I I K) from identity_eq_one I, Matrix.det_one]

/-- A determinant of the book, as a function of the columns `v b` of the matrix `fun a b => v b a`, is an
alternating multilinear map. -/
noncomputable def toAlternatingMap {d : (I → I → K) → K} (hd : IsDeterminant K I d) :
    (I → K) [⋀^I]→ₗ[K] K :=
  have hlin : ∀ (A : I → I → K) (j : I) (u w : I → K) (c : K),
      d (replaceColumn A j fun a => u a + c * w a) = d (replaceColumn A j u) + c * d (replaceColumn A j w) :=
    hd.1
  have hupd : ∀ [DecidableEq I] (v : I → I → K) (j : I) (x : I → K),
      (fun a b => Function.update v j x b a) = replaceColumn (fun a b => v b a) j x := fun v j x => by
    funext a b
    by_cases h : b = j
    · subst h; simp [replaceColumn]
    · simp [replaceColumn, h]
  have hzero : ∀ (A : I → I → K) (j : I), d (replaceColumn A j 0) = 0 := fun A j => by
    have h := hlin A j 0 0 1
    rw [show (fun a => (0 : I → K) a + 1 * (0 : I → K) a) = 0 from funext fun a => by simp, one_mul] at h
    exact left_eq_add.1 h
  { toFun := fun v => d fun a b => v b a
    map_update_add' := fun v j x y => by
      simp only [hupd]
      have h := hlin (fun a b => v b a) j x y 1
      rwa [one_mul, show (fun a => x a + 1 * y a) = x + y from funext fun a => by simp] at h
    map_update_smul' := fun v j c x => by
      simp only [hupd, smul_eq_mul]
      have h := hlin (fun a b => v b a) j 0 x c
      rwa [hzero, zero_add, show (fun a => (0 : I → K) a + c * x a) = c • x from funext fun a => by simp] at h
    map_eq_zero_of_eq' := fun v i j hij hne => hd.2.1 _ i j hne fun a => congrFun hij a }

/-- **The determinant is unique**: a determinant of the book is Mathlib's `Matrix.det`. -/
theorem eq_det_of_isDeterminant [Fintype I] [DecidableEq I] {d : (I → I → K) → K} (hd : IsDeterminant K I d) :
    d = fun A => Matrix.det (Matrix.of A) := by
  have h := (toAlternatingMap hd).eq_smul_basis_det (Pi.basisFun K I)
  have h1 : toAlternatingMap hd (Pi.basisFun K I) = 1 := by
    show d (fun a b => Pi.basisFun K I b a) = 1
    have h2 : (fun a b => Pi.basisFun K I b a) = identity I := by
      rw [identity_eq_one]
      funext a b
      rw [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
    rw [h2]
    exact hd.2.2
  funext A
  have h3 := congrArg (fun f : (I → K) [⋀^I]→ₗ[K] K => f fun b a => A a b) h
  simp only [h1, one_smul] at h3
  exact h3.trans (by
    rw [Module.Basis.det_apply]
    congr 1)

end

/-! ## The claims -/

theorem determinantExistsUnique : TheoryLayer.Determinants.DeterminantExistsUnique := by
  intro K _ I _
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  exact ⟨fun A => Matrix.det (Matrix.of A), isDeterminant_det, fun d hd => eq_det_of_isDeterminant hd⟩

/-- The claims of the book `TheoryLayer.Books.Determinants`, under its assumption (the claims of the book
`LinearAlgebra`). -/
theorem claims : TheoryLayer.Determinants.Claims :=
  { TheoryLayer.Proofs.LinearAlgebra.claims with determinantExistsUnique := determinantExistsUnique }

/-! ## Bridges -/

section Bridges

variable [c : TheoryLayer.Determinants.Claims] {K : Type} [TheoryLayer.Fields.Field K] {I J : Type}

/-- **Bridge: the book's determinant is Mathlib's `Matrix.det`.** -/
theorem det_eq [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] (A : I → I → K) :
    TheoryLayer.Determinants.det A = Matrix.det (Matrix.of A) :=
  congrFun (eq_det_of_isDeterminant (the_spec (c.determinantExistsUnique K I))) A

/-- **Bridge: the book's minor** of `A` at `ρ` is the determinant of Mathlib's submatrix `(Matrix.of A).submatrix ρ id`
(the rows `ρ b`, all columns). -/
theorem minor_eq [TheoryLayer.Sets.Finite J] [Fintype J] [DecidableEq J] (A : I → J → K) (ρ : J → I) :
    TheoryLayer.Determinants.minor A ρ = Matrix.det ((Matrix.of A).submatrix ρ id) :=
  det_eq _

end Bridges

end TheoryLayer.Proofs.Determinants
