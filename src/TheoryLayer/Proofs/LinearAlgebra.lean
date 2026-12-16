import Mathlib
import TheoryLayer.Proofs.Logic
import TheoryLayer.Books.LinearAlgebra
import TheoryLayer.Proofs.Sets
import TheoryLayer.Proofs.Fields

/-!
# Proofs for the book `TheoryLayer.Books.LinearAlgebra`

Untrusted proof code. The book assumes the claims of the book `Fields`; here the assumption is provided from their
proofs (a scoped instance). The book's sum is Mathlib's finite sum, its identity matrix is Mathlib's `1`, and its
product, application, trace and transpose are Mathlib's operations on `Matrix`. The claims of the book follow from
Mathlib's theorems on matrices.
-/

noncomputable section

namespace TheoryLayer.Proofs.LinearAlgebra

open TheoryLayer.Numbers (Arithmetic)
open TheoryLayer.Logic (the)
open TheoryLayer.Proofs.Logic (the_spec eq_the)
open TheoryLayer.LinearAlgebra (identity product apply trace transpose IsInverse IsInvertible)
open TheoryLayer.Fields (sum)
open TheoryLayer.Proofs.Fields

/-- The claims of `Fields` hold. -/
scoped instance assumeFields : TheoryLayer.Fields.Claims :=
  TheoryLayer.Proofs.Fields.claims

/-- A type which is finite in the sense of the book is finite in the sense of Mathlib. -/
theorem finite_of_finite (A : Type) [h : TheoryLayer.Sets.Finite A] : _root_.Finite A :=
  (TheoryLayer.Proofs.Sets.finite_iff_finite A).1 h

/-- A type which is finite in the sense of Mathlib is finite in the sense of the book. -/
theorem finite_of_mathlib (A : Type) [h : _root_.Finite A] : TheoryLayer.Sets.Finite A :=
  (TheoryLayer.Proofs.Sets.finite_iff_finite A).2 h

/-! ## Bridge lemmas: the book's operations are Mathlib's -/

section Bridge

variable {K : Type} [TheoryLayer.Fields.Field K] {I J L : Type}

/-- **The book's sum is Mathlib's finite sum.** -/
theorem sum_eq {A : Type} [hA : TheoryLayer.Sets.Finite A] (f : A → K) : sum f = ∑ᶠ x, f x :=
  (isSum_iff hA.isFinite f _).1 (the_spec (assumeFields.sumExistsUnique K A f hA.isFinite))

/-- The book's sum over a `Fintype` is Mathlib's `Finset.sum`. -/
theorem sum_eq_sum {A : Type} [TheoryLayer.Sets.Finite A] [Fintype A] (f : A → K) : sum f = ∑ x, f x := by
  rw [sum_eq, finsum_eq_sum_of_fintype]

open Classical in
/-- The book's identity matrix is `fun i j => if i = j then 1 else 0`. -/
theorem identity_eq (I : Type) : (identity I : I → I → K) = fun i j => if i = j then (1 : K) else 0 := rfl

/-- The book's identity matrix is Mathlib's `1`. -/
theorem identity_eq_one (I : Type) [DecidableEq I] : (identity I : I → I → K) = (1 : _root_.Matrix I I K) := by
  rw [identity_eq]
  funext i j
  rw [Matrix.one_apply]
  congr

/-- The entries of the book's product. -/
theorem product_apply [TheoryLayer.Sets.Finite J] [Fintype J] (A : I → J → K) (B : J → L → K) (i : I) (l : L) :
    product A B i l = ∑ j, A i j * B j l :=
  sum_eq_sum _

/-- **The book's product is Mathlib's product of matrices.** -/
theorem product_eq [TheoryLayer.Sets.Finite J] [Fintype J] (A : I → J → K) (B : J → L → K) :
    product A B = Matrix.of A * Matrix.of B := by
  funext i l
  rw [product_apply, Matrix.mul_apply]; rfl

/-- The book's application of a matrix to a vector is Mathlib's `Matrix.mulVec`. -/
theorem apply_eq [TheoryLayer.Sets.Finite J] [Fintype J] (A : I → J → K) (v : J → K) :
    apply A v = Matrix.mulVec (Matrix.of A) v := by
  funext i
  exact sum_eq_sum _

/-- The book's trace is Mathlib's `Matrix.trace`. -/
theorem trace_eq [TheoryLayer.Sets.Finite I] [Fintype I] (A : I → I → K) :
    trace A = Matrix.trace (Matrix.of A) :=
  sum_eq_sum _

omit [TheoryLayer.Fields.Field K] in
/-- The book's transpose is Mathlib's `Matrix.transpose`. -/
theorem transpose_eq (A : I → J → K) : transpose A = Matrix.transpose (Matrix.of A) := rfl

/-- The book's `IsInverse` in terms of Mathlib's matrices. -/
theorem isInverse_iff [TheoryLayer.Sets.Finite I] [TheoryLayer.Sets.Finite J] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → J → K) (B : J → I → K) :
    IsInverse A B ↔ Matrix.of A * Matrix.of B = 1 ∧
      Matrix.of B * Matrix.of A = 1 := by
  unfold TheoryLayer.LinearAlgebra.IsInverse
  rw [product_eq, product_eq, identity_eq_one, identity_eq_one]
  exact Iff.rfl

end Bridge

/-! ## The claims -/

theorem productAssociative : TheoryLayer.LinearAlgebra.ProductAssociative := by
  intro K _ I J L M _ _ A B C
  have := finite_of_finite J
  have := finite_of_finite L
  let := Fintype.ofFinite J
  let := Fintype.ofFinite L
  rw [product_eq, product_eq, product_eq, product_eq]
  exact Matrix.mul_assoc _ _ _

theorem identityNeutral : TheoryLayer.LinearAlgebra.IdentityNeutral := by
  classical
  intro K _ I J _ _ A
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [product_eq, product_eq, identity_eq_one, identity_eq_one]
  exact ⟨Matrix.one_mul _, Matrix.mul_one _⟩

theorem transposeProduct : TheoryLayer.LinearAlgebra.TransposeProduct := by
  intro K _ I J L _ A B
  have := finite_of_finite J
  let := Fintype.ofFinite J
  rw [product_eq, product_eq]
  exact Matrix.transpose_mul _ _

theorem traceProduct : TheoryLayer.LinearAlgebra.TraceProduct := by
  intro K _ I J _ _ A B
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [trace_eq, trace_eq, product_eq, product_eq]
  exact Matrix.trace_mul_comm _ _

theorem invertibleSquare : TheoryLayer.LinearAlgebra.InvertibleSquare := by
  classical
  intro K _ I J _ _ A ⟨B, hB⟩
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have : Nontrivial K := ⟨0, 1, TheoryLayer.Fields.Field.isField.zero_ne_one⟩
  obtain ⟨h1, h2⟩ := (isInverse_iff A B).1 hB
  let e : (J → K) ≃ₗ[K] (I → K) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (Matrix.of A)) (Matrix.toLin' (Matrix.of B))
      (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
  have hcard : Fintype.card I = Fintype.card J := by
    have := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  obtain ⟨f⟩ := Fintype.card_eq.1 hcard
  exact ⟨f, (TheoryLayer.Proofs.Sets.bijective_iff f).2 f.bijective⟩

/-- The claims of the book `TheoryLayer.Books.LinearAlgebra`, under its assumption (the claims of the book `Fields`). -/
theorem inverseExistsUnique : TheoryLayer.LinearAlgebra.InverseExistsUnique := by
  intro K _ I J _ _ A h
  obtain ⟨B, hB⟩ := h
  refine ⟨B, hB, fun B' hB' => ?_⟩
  calc B' = TheoryLayer.LinearAlgebra.product B' (TheoryLayer.LinearAlgebra.identity I) :=
        ((identityNeutral K J I B').2).symm
    _ = TheoryLayer.LinearAlgebra.product B' (TheoryLayer.LinearAlgebra.product A B) := by rw [hB.1]
    _ = TheoryLayer.LinearAlgebra.product (TheoryLayer.LinearAlgebra.product B' A) B :=
        (productAssociative K J I J I B' A B).symm
    _ = TheoryLayer.LinearAlgebra.product (TheoryLayer.LinearAlgebra.identity J) B := by rw [hB'.2]
    _ = B := (identityNeutral K J I B).1

theorem claims : TheoryLayer.LinearAlgebra.Claims where
  fields := assumeFields
  matrixInverseExistsUnique := inverseExistsUnique
  productAssociative := productAssociative
  identityNeutral := identityNeutral
  transposeProduct := transposeProduct
  traceProduct := traceProduct
  invertibleSquare := invertibleSquare

end TheoryLayer.Proofs.LinearAlgebra
