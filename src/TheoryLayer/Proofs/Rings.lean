import Mathlib
import TheoryLayer.Books.Rings
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.Sets
import TheoryLayer.Proofs.Fields

/-!
# Proofs for the book `TheoryLayer.Books.Rings`

Untrusted proof code. The book assumes no claims of other books.

**Bridges** (the book's notions are Mathlib's):

* `commRingOfIsCommRing`, and the scoped instance `commRingOfCommRing`: a commutative ring of the book is a
  commutative ring of Mathlib with the same operations (`add_def`, `mul_def`, `neg_def`, `zero_def`, `one_def`);
* `isRingSum_iff`: the book's `IsRingSum f s` says `s = ∑ᶠ x, f x`; with the first claim, `ringSum_eq` and
  `ringSum_eq_sum` (the book's `ringSum f` is Mathlib's `∑ᶠ x, f x`, and `∑ x, f x` over a `Fintype`);
* `ringIdentity_eq_one`: the book's identity matrix is Mathlib's `1`;
* `ringProduct_eq`: the book's product of matrices is Mathlib's `Matrix.of A * Matrix.of B`;
* `isRingInverse_iff`, `isRingInvertible_iff_isUnit` (square matrices): inverses are Mathlib's;
* `ringSum_eq_fieldsSum`, `ringProduct_eq_product`: for a field, `ringSum` and `ringProduct` are the sum of the book
  `Fields` and the product of the book `LinearAlgebra`.

The claims follow from Mathlib's `Matrix.mul_assoc`, `Matrix.one_mul`, `Matrix.mul_one`.
-/

noncomputable section

namespace TheoryLayer.Proofs.Rings

open TheoryLayer.Numbers (Arithmetic)
open TheoryLayer.Sets (Subset IsFinite)
open TheoryLayer.Logic (the)
open TheoryLayer.Proofs.Logic (the_spec eq_the)
open TheoryLayer.Rings (IsCommRing IsRingSubsetSums IsRingSum ringSum ringIdentity ringProduct IsRingInverse
  IsRingInvertible)

/-! ## The book's commutative rings as Mathlib rings -/

/-- A type with the book's commutative ring axioms as a commutative ring of Mathlib, with the same operations. -/
@[reducible] def commRingOfIsCommRing {K : Type} [Arithmetic K] (h : IsCommRing K) : _root_.CommRing K :=
  letI : Zero K := ⟨Arithmetic.zero⟩
  letI : One K := ⟨Arithmetic.one⟩
  letI : Add K := ⟨Arithmetic.add⟩
  letI : Mul K := ⟨Arithmetic.mul⟩
  letI : Neg K := ⟨Arithmetic.neg⟩
  _root_.CommRing.ofMinimalAxioms h.add_assoc
    (fun a => by
      show Arithmetic.add Arithmetic.zero a = a
      rw [h.add_comm]; exact h.add_zero a)
    (fun a => by
      show Arithmetic.add (Arithmetic.neg a) a = Arithmetic.zero
      rw [h.add_comm]; exact h.add_neg a)
    h.mul_assoc h.mul_comm
    (fun a => by
      show Arithmetic.mul Arithmetic.one a = a
      rw [h.mul_comm]; exact h.mul_one a)
    h.mul_add

/-- Conversely, the operations of a commutative ring of Mathlib satisfy the book's axioms. -/
theorem isCommRing_of_commRing {K : Type} [Arithmetic K] (R : _root_.CommRing K)
    (h0 : (Arithmetic.zero : K) = R.zero) (h1 : (Arithmetic.one : K) = R.one)
    (hadd : ∀ a b : K, Arithmetic.add a b = R.add a b) (hneg : ∀ a : K, Arithmetic.neg a = R.neg a)
    (hmul : ∀ a b : K, Arithmetic.mul a b = R.mul a b) : IsCommRing K := by
  let _ := R
  refine ⟨fun a b c => ?_, fun a b => ?_, fun a => ?_, fun a => ?_, fun a b c => ?_, fun a b => ?_, fun a => ?_,
    fun a b c => ?_⟩ <;>
    simp only [hadd, hneg, hmul, h0, h1]
  · exact add_assoc a b c
  · exact add_comm a b
  · exact add_zero a
  · exact add_neg_cancel a
  · exact mul_assoc a b c
  · exact mul_comm a b
  · exact mul_one a
  · exact mul_add a b c

section

variable {K : Type} [TheoryLayer.Rings.CommRing K]

/-- The book's commutative ring as a commutative ring of Mathlib, with the same operations. -/
scoped instance (priority := 50) commRingOfCommRing : _root_.CommRing K :=
  commRingOfIsCommRing TheoryLayer.Rings.CommRing.isCommRing

theorem add_def (a b : K) : Arithmetic.add a b = a + b := rfl
theorem mul_def (a b : K) : Arithmetic.mul a b = a * b := rfl
theorem neg_def (a : K) : Arithmetic.neg a = -a := rfl
theorem sub_def (a b : K) : Arithmetic.add a (Arithmetic.neg b) = a - b := (sub_eq_add_neg a b).symm
theorem zero_def : (Arithmetic.zero : K) = 0 := rfl
theorem one_def : (Arithmetic.one : K) = 1 := rfl

end

/-! ## Sums -/

section Sums

variable {K : Type} [TheoryLayer.Rings.CommRing K] {A : Type}

/-- On a finite type, the sums over the subsets are Mathlib's finite sums. -/
theorem isRingSubsetSums_finsum [_root_.Finite A] (f : A → K) :
    IsRingSubsetSums f (fun S : Subset A => ∑ᶠ x ∈ {x : A | S x}, f x) :=
  ⟨finsum_mem_empty, fun S x hx => by
    show ∑ᶠ y ∈ insert x {y : A | S y}, f y = (∑ᶠ y ∈ {y : A | S y}, f y) + f x
    rw [finsum_mem_insert f (show x ∉ {y : A | S y} from hx) (Set.toFinite _), add_comm]⟩

/-- On a finite type, a function giving the sums over the subsets is Mathlib's finite sum. -/
theorem eq_finsum_of_isRingSubsetSums [_root_.Finite A] {f : A → K} {σ : Subset A → K}
    (h : IsRingSubsetSums f σ) (S : Set A) : σ S = ∑ᶠ x ∈ S, f x := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => rw [finsum_mem_empty]; exact h.1
  | @insert a s ha hs ih =>
    rw [finsum_mem_insert f ha hs, add_comm, ← ih]
    exact h.2 s a ha

/-- **Bridge: the book's sum is Mathlib's finite sum.** -/
theorem isRingSum_iff (hA : IsFinite A) (f : A → K) (s : K) : IsRingSum f s ↔ s = ∑ᶠ x, f x := by
  have := TheoryLayer.Proofs.Fields.finite_of_isFinite hA
  constructor
  · rintro ⟨-, σ, hσ, rfl⟩
    rw [← finsum_mem_univ]
    exact eq_finsum_of_isRingSubsetSums hσ Set.univ
  · rintro rfl
    exact ⟨hA, _, isRingSubsetSums_finsum f, finsum_mem_univ f⟩

theorem ringSumExistsUnique : TheoryLayer.Rings.RingSumExistsUnique := fun _ _ _ f hA =>
  ⟨∑ᶠ x, f x, (isRingSum_iff hA f _).2 rfl, fun _ hy => (isRingSum_iff hA f _).1 hy⟩

end Sums

/-- The first claim of the book `TheoryLayer.Books.Rings`. -/
theorem claims1 : TheoryLayer.Rings.Claims1 := ⟨ringSumExistsUnique⟩

/-! ## Bridges: the book's matrices are Mathlib's

These hold under any proof of the first claim (it is a proposition). -/

section Bridge

variable [TheoryLayer.Rings.Claims1] {K : Type} [TheoryLayer.Rings.CommRing K] {I J L : Type}

/-- **Bridge: the book's `ringSum` is Mathlib's finite sum.** -/
theorem ringSum_eq {A : Type} [hA : TheoryLayer.Sets.Finite A] (f : A → K) : ringSum f = ∑ᶠ x, f x :=
  (isRingSum_iff hA.isFinite f _).1 (the_spec _)

/-- **Bridge: the book's `ringSum` over a `Fintype` is Mathlib's `Finset.sum`.** -/
theorem ringSum_eq_sum {A : Type} [TheoryLayer.Sets.Finite A] [Fintype A] (f : A → K) : ringSum f = ∑ x, f x := by
  rw [ringSum_eq, finsum_eq_sum_of_fintype]

omit [TheoryLayer.Rings.Claims1] in
open Classical in
/-- The book's identity matrix is `fun i j => if i = j then 1 else 0`. -/
theorem ringIdentity_eq (I : Type) : (ringIdentity I : I → I → K) = fun i j => if i = j then (1 : K) else 0 := rfl

omit [TheoryLayer.Rings.Claims1] in
/-- **Bridge: the book's identity matrix is Mathlib's `1`.** -/
theorem ringIdentity_eq_one (I : Type) [DecidableEq I] :
    (ringIdentity I : I → I → K) = (1 : _root_.Matrix I I K) := by
  rw [ringIdentity_eq]
  funext i j
  rw [Matrix.one_apply]
  congr

/-- The entries of the book's product. -/
theorem ringProduct_apply [TheoryLayer.Sets.Finite J] [Fintype J] (A : I → J → K) (B : J → L → K) (i : I) (l : L) :
    ringProduct A B i l = ∑ j, A i j * B j l :=
  ringSum_eq_sum _

/-- **Bridge: the book's product of matrices is Mathlib's.** -/
theorem ringProduct_eq [TheoryLayer.Sets.Finite J] [Fintype J] (A : I → J → K) (B : J → L → K) :
    ringProduct A B = Matrix.of A * Matrix.of B := by
  funext i l
  rw [ringProduct_apply, Matrix.mul_apply]; rfl

/-- **Bridge: the book's `IsRingInverse` in terms of Mathlib's matrices.** -/
theorem isRingInverse_iff [TheoryLayer.Sets.Finite I] [TheoryLayer.Sets.Finite J] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → J → K) (B : J → I → K) :
    IsRingInverse A B ↔ Matrix.of A * Matrix.of B = 1 ∧ Matrix.of B * Matrix.of A = 1 := by
  unfold TheoryLayer.Rings.IsRingInverse
  rw [ringProduct_eq, ringProduct_eq, ringIdentity_eq_one, ringIdentity_eq_one]
  exact Iff.rfl

/-- **Bridge: a square matrix is invertible in the book's sense iff it is a unit of Mathlib's matrix ring.** -/
theorem isRingInvertible_iff_isUnit [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] (A : I → I → K) :
    IsRingInvertible A ↔ IsUnit (Matrix.of A) := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨h1, h2⟩ := (isRingInverse_iff A B).1 hB
    exact ⟨⟨Matrix.of A, Matrix.of B, h1, h2⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun i j => ((u⁻¹ : (_root_.Matrix I I K)ˣ) : _root_.Matrix I I K) i j,
      (isRingInverse_iff _ _).2 ⟨?_, ?_⟩⟩
    · show Matrix.of A * ((u⁻¹ : (_root_.Matrix I I K)ˣ) : _root_.Matrix I I K) = 1
      rw [show Matrix.of A = (u : _root_.Matrix I I K) from hu.symm]
      exact u.mul_inv
    · show ((u⁻¹ : (_root_.Matrix I I K)ˣ) : _root_.Matrix I I K) * Matrix.of A = 1
      rw [show Matrix.of A = (u : _root_.Matrix I I K) from hu.symm]
      exact u.inv_mul

/-- **For a field, the book's `ringSum` is the sum of the book `Fields`.** -/
theorem ringSum_eq_fieldsSum [TheoryLayer.Fields.Claims] {F : Type} [TheoryLayer.Fields.Field F] {A : Type}
    [TheoryLayer.Sets.Finite A] (f : A → F) : ringSum f = TheoryLayer.Fields.sum f :=
  (eq_the _ _ (the_spec (TheoryLayer.Fields.Claims.sumExistsUnique F A f TheoryLayer.Sets.Finite.isFinite))).symm

/-- **For a field, the book's `ringProduct` is the product of the book `LinearAlgebra`.** -/
theorem ringProduct_eq_product [TheoryLayer.Fields.Claims] {F : Type} [TheoryLayer.Fields.Field F]
    [TheoryLayer.Sets.Finite J] (A : I → J → F) (B : J → L → F) :
    ringProduct A B = TheoryLayer.LinearAlgebra.product A B :=
  funext fun _ => funext fun _ => ringSum_eq_fieldsSum _

end Bridge

/-! ## The claims on matrices -/

/-- A type which is finite in the sense of the book is finite in the sense of Mathlib. -/
theorem finite_of_finite (A : Type) [h : TheoryLayer.Sets.Finite A] : _root_.Finite A :=
  (TheoryLayer.Proofs.Sets.finite_iff_finite A).1 h

section Claims

variable [TheoryLayer.Rings.Claims1]

theorem ringProductAssociative : TheoryLayer.Rings.RingProductAssociative := by
  intro K _ I J L M _ _ A B C
  have := finite_of_finite J
  have := finite_of_finite L
  let := Fintype.ofFinite J
  let := Fintype.ofFinite L
  rw [ringProduct_eq, ringProduct_eq, ringProduct_eq, ringProduct_eq]
  exact Matrix.mul_assoc _ _ _

theorem ringIdentityNeutral : TheoryLayer.Rings.RingIdentityNeutral := by
  classical
  intro K _ I J _ _ A
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [ringProduct_eq, ringProduct_eq, ringIdentity_eq_one, ringIdentity_eq_one]
  exact ⟨Matrix.one_mul _, Matrix.mul_one _⟩

theorem ringInverseExistsUnique : TheoryLayer.Rings.RingInverseExistsUnique := by
  intro K _ I J _ _ A h
  obtain ⟨B, hB⟩ := h
  refine ⟨B, hB, fun B' hB' => ?_⟩
  calc B' = ringProduct B' (ringIdentity I) := ((ringIdentityNeutral K J I B').2).symm
    _ = ringProduct B' (ringProduct A B) := by rw [hB.1]
    _ = ringProduct (ringProduct B' A) B := (ringProductAssociative K J I J I B' A B).symm
    _ = ringProduct (ringIdentity J) B := by rw [hB'.2]
    _ = B := (ringIdentityNeutral K J I B).1

end Claims

/-- The claims of the book `TheoryLayer.Books.Rings`. -/
theorem claims : TheoryLayer.Rings.Claims :=
  { claims1 with
    ringProductAssociative := @ringProductAssociative claims1
    ringIdentityNeutral := @ringIdentityNeutral claims1
    ringInverseExistsUnique := @ringInverseExistsUnique claims1 }

end TheoryLayer.Proofs.Rings
