import Mathlib
import TheoryLayer.Books.Fields
import TheoryLayer.Proofs.Numbers

/-!
# Proofs for the book `TheoryLayer.Books.Fields`

Untrusted proof code. A type with the book's field axioms gets Mathlib's structure `CommRing` with the same
operations (a scoped instance, active only in the namespace `TheoryLayer.Proofs.Fields`), and a Mathlib `Field`
structure with a chosen inverse. The book's finiteness is Mathlib's, the book's sum is Mathlib's finite sum, and the
claims of the book hold.
-/

noncomputable section

namespace TheoryLayer.Proofs.Fields

open TheoryLayer.Numbers (Arithmetic Reals NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval HasSize IsFinite)
open TheoryLayer.Fields (IsField IsSubsetSums IsSum)
open TheoryLayer.Proofs.Numbers

/-! ## The book's fields as Mathlib rings and fields -/

/-- A type with the book's field axioms as a commutative ring of Mathlib, with the same operations. -/
@[reducible] def commRingOfIsField {K : Type} [Arithmetic K] (h : IsField K) : CommRing K :=
  letI : Zero K := ⟨Arithmetic.zero⟩
  letI : One K := ⟨Arithmetic.one⟩
  letI : Add K := ⟨Arithmetic.add⟩
  letI : Mul K := ⟨Arithmetic.mul⟩
  letI : Neg K := ⟨Arithmetic.neg⟩
  CommRing.ofMinimalAxioms h.add_assoc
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

section

variable {K : Type} [TheoryLayer.Fields.Field K]

/-- The book's field as a commutative ring of Mathlib, with the same operations. -/
scoped instance (priority := 50) commRingOfField : CommRing K :=
  commRingOfIsField TheoryLayer.Fields.Field.isField

theorem add_def (a b : K) : Arithmetic.add a b = a + b := rfl
theorem mul_def (a b : K) : Arithmetic.mul a b = a * b := rfl
theorem neg_def (a : K) : Arithmetic.neg a = -a := rfl
theorem sub_def (a b : K) : Arithmetic.add a (Arithmetic.neg b) = a - b := (sub_eq_add_neg a b).symm
theorem zero_def : (Arithmetic.zero : K) = 0 := rfl
theorem one_def : (Arithmetic.one : K) = 1 := rfl

open Classical in
/-- The book's field as a field of Mathlib, extending the ring structure `commRingOfField`; the inverse is chosen.
Not an instance. -/
@[reducible] noncomputable def fieldOfField : _root_.Field K where
  __ := (commRingOfField : CommRing K)
  inv a := if h : a = 0 then 0 else Classical.choose (TheoryLayer.Fields.Field.isField.exists_inv a h)
  exists_pair_ne := ⟨0, 1, TheoryLayer.Fields.Field.isField.zero_ne_one⟩
  mul_inv_cancel a h := by
    show a * (if h : a = 0 then 0 else Classical.choose (TheoryLayer.Fields.Field.isField.exists_inv a h)) = 1
    rw [dite_eq_right h]; exact Classical.choose_spec (TheoryLayer.Fields.Field.isField.exists_inv a h)
  inv_zero := dite_eq_left rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end

/-! ## The real and the complex numbers are fields -/

theorem realsField : TheoryLayer.Fields.RealsField := fun R _ =>
  { add_assoc := Reals.isReals.isOrderedRing.add_assoc
    add_comm := Reals.isReals.isOrderedRing.add_comm
    add_zero := Reals.isReals.isOrderedRing.add_zero
    add_neg := Reals.isReals.isOrderedRing.add_neg
    mul_assoc := Reals.isReals.isOrderedRing.mul_assoc
    mul_comm := Reals.isReals.isOrderedRing.mul_comm
    mul_one := Reals.isReals.isOrderedRing.mul_one
    mul_add := Reals.isReals.isOrderedRing.mul_add
    zero_ne_one := (zero_ne_one : (0 : R) ≠ 1)
    exists_inv := Reals.isReals.exists_inv }

section Complex

open TheoryLayer.Numbers (Complex)

variable {R : Type} [Reals R]

omit [Reals R] in
theorem complex_ext {z w : Complex R} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; cases h1; cases h2; rfl

theorem re_add (z w : Complex R) : (Arithmetic.add z w).re = z.re + w.re := rfl
theorem im_add (z w : Complex R) : (Arithmetic.add z w).im = z.im + w.im := rfl
theorem re_neg (z : Complex R) : (Arithmetic.neg z).re = -z.re := rfl
theorem im_neg (z : Complex R) : (Arithmetic.neg z).im = -z.im := rfl
theorem re_mul (z w : Complex R) : (Arithmetic.mul z w).re = z.re * w.re - z.im * w.im :=
  (sub_eq_add_neg _ _).symm
theorem im_mul (z w : Complex R) : (Arithmetic.mul z w).im = z.re * w.im + z.im * w.re := rfl
theorem re_zero : (Arithmetic.zero : Complex R).re = 0 := rfl
theorem im_zero : (Arithmetic.zero : Complex R).im = 0 := rfl
theorem re_one : (Arithmetic.one : Complex R).re = 1 := rfl
theorem im_one : (Arithmetic.one : Complex R).im = 0 := rfl

theorem complexIsField (R : Type) [Reals R] : IsField (Complex R) where
  add_assoc a b c := by
    apply complex_ext <;> simp only [re_add, im_add] <;> ring
  add_comm a b := by
    apply complex_ext <;> simp only [re_add, im_add] <;> ring
  add_zero a := by
    apply complex_ext <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  add_neg a := by
    apply complex_ext <;> simp only [re_add, im_add, re_neg, im_neg, re_zero, im_zero] <;> ring
  mul_assoc a b c := by
    apply complex_ext <;> simp only [re_mul, im_mul] <;> ring
  mul_comm a b := by
    apply complex_ext <;> simp only [re_mul, im_mul] <;> ring
  mul_one a := by
    apply complex_ext <;> simp only [re_mul, im_mul, re_one, im_one] <;> ring
  mul_add a b c := by
    apply complex_ext <;> simp only [re_mul, im_mul, re_add, im_add] <;> ring
  zero_ne_one h := by
    have h1 := congrArg TheoryLayer.Numbers.Complex.re h
    rw [re_zero, re_one] at h1
    exact zero_ne_one h1
  exists_inv a ha := by
    have hn : a.re * a.re + a.im * a.im ≠ 0 := fun h0 => by
      obtain ⟨h1, h2⟩ := (mul_self_add_mul_self_eq_zero (a := a.re) (b := a.im)).1 h0
      exact ha (complex_ext h1 h2)
    obtain ⟨b, hb⟩ := Reals.isReals.exists_inv _ hn
    have hb' : (a.re * a.re + a.im * a.im) * b = 1 := hb
    refine ⟨⟨a.re * b, -a.im * b⟩, ?_⟩
    apply complex_ext <;> simp only [re_mul, im_mul, re_one, im_one]
    · linear_combination hb'
    · ring

theorem complexField : TheoryLayer.Fields.ComplexField := fun R _ => complexIsField R

end Complex

/-! ## Finite types -/

theorem Elem.ext' {A : Type} {S : Subset A} {x y : Elem S} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- A type which is finite in the sense of the book is finite in the sense of Mathlib. -/
theorem finite_of_isFinite {A : Type} (h : IsFinite A) : _root_.Finite A := by
  obtain ⟨N, n, -, f, hinj, -⟩ := h
  have hfin : Set.Finite {i : N.Z | 1 ≤ i ∧ i ≤ n} :=
    ((Set.finite_Icc 1 (intEquiv N.Z n)).preimage (intEquiv N.Z).injective.injOn).subset
      fun i hi => ⟨by simpa using OrderHomClass.mono (intEquiv N.Z) hi.1, OrderHomClass.mono (intEquiv N.Z) hi.2⟩
  have := hfin.to_subtype
  exact Finite.of_injective (fun a => (⟨(f a).val, (f a).mem⟩ : {i : N.Z | 1 ≤ i ∧ i ≤ n}))
    (fun a b hab => hinj a b (Elem.ext' (Subtype.mk.inj hab)))

/-- A type which is finite in the sense of Mathlib is finite in the sense of the book. -/
theorem isFinite_of_finite (A : Type) [_root_.Finite A] : IsFinite A := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨mathlibNumberSystem, ((n : ℤ) : ℤ), lt_or_eq_of_le (Int.natCast_nonneg n), ?_⟩
  have hmem : ∀ a : A, (1 : ℤ) ≤ (e a : ℤ) + 1 ∧ ((e a : ℤ) + 1 ≤ n) := fun a =>
    ⟨by omega, by have := (e a).isLt; omega⟩
  refine ⟨fun a => ⟨(((e a : ℕ) : ℤ) + 1 : ℤ), lt_or_eq_of_le (hmem a).1, lt_or_eq_of_le (hmem a).2⟩, ?_, ?_⟩
  · intro a b hab
    have h1 : (((e a : ℕ) : ℤ) + 1 : ℤ) = ((e b : ℕ) : ℤ) + 1 := congrArg Elem.val hab
    exact e.injective (Fin.ext (by omega))
  · rintro ⟨(i : ℤ), hi1, hi2⟩
    have h1 : (1 : ℤ) ≤ i := le_of_lt_or_eq hi1
    have h2 : i ≤ (n : ℤ) := le_of_lt_or_eq hi2
    refine ⟨e.symm ⟨(i - 1 : ℤ).toNat, by omega⟩, Elem.ext' ?_⟩
    show ((((e (e.symm ⟨(i - 1).toNat, _⟩) : Fin n) : ℕ) : ℤ) + 1 : ℤ) = i
    rw [Equiv.apply_symm_apply]
    show ((((i - 1 : ℤ).toNat : ℕ) : ℤ) + 1 : ℤ) = i
    omega

theorem isFinite_iff_finite (A : Type) : IsFinite A ↔ _root_.Finite A :=
  ⟨finite_of_isFinite, fun _ => isFinite_of_finite A⟩

/-! ## Sums -/

section Sums

variable {K : Type} [TheoryLayer.Fields.Field K] {A : Type}

/-- On a finite type, the sums over the subsets are Mathlib's finite sums. -/
theorem isSubsetSums_finsum [_root_.Finite A] (f : A → K) :
    IsSubsetSums f (fun S : Subset A => ∑ᶠ x ∈ {x : A | S x}, f x) :=
  ⟨finsum_mem_empty, fun S x hx => by
    show ∑ᶠ y ∈ insert x {y : A | S y}, f y = (∑ᶠ y ∈ {y : A | S y}, f y) + f x
    rw [finsum_mem_insert f (show x ∉ {y : A | S y} from hx) (Set.toFinite _), add_comm]⟩

/-- On a finite type, a function giving the sums over the subsets is Mathlib's finite sum. -/
theorem eq_finsum_of_isSubsetSums [_root_.Finite A] {f : A → K} {σ : Subset A → K} (h : IsSubsetSums f σ)
    (S : Set A) : σ S = ∑ᶠ x ∈ S, f x := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => rw [finsum_mem_empty]; exact h.1
  | @insert a s ha hs ih =>
    rw [finsum_mem_insert f ha hs, add_comm, ← ih]
    exact h.2 s a ha

/-- **The book's sum is Mathlib's finite sum.** -/
theorem isSum_iff (hA : IsFinite A) (f : A → K) (s : K) : IsSum f s ↔ s = ∑ᶠ x, f x := by
  have := finite_of_isFinite hA
  constructor
  · rintro ⟨-, σ, hσ, rfl⟩
    rw [← finsum_mem_univ]
    exact eq_finsum_of_isSubsetSums hσ Set.univ
  · rintro rfl
    exact ⟨hA, _, isSubsetSums_finsum f, finsum_mem_univ f⟩

/-- The book's sum over a `Fintype` is Mathlib's `Finset.sum`. -/
theorem isSum_iff_sum [Fintype A] (f : A → K) (s : K) : IsSum f s ↔ s = ∑ x, f x := by
  rw [isSum_iff (isFinite_of_finite A), finsum_eq_sum_of_fintype]

theorem sumExistsUnique : TheoryLayer.Fields.SumExistsUnique := fun _ _ _ f hA =>
  ⟨∑ᶠ x, f x, (isSum_iff hA f _).2 rfl, fun _ hy => (isSum_iff hA f _).1 hy⟩

end Sums

/-- The claims of the book `TheoryLayer.Books.Fields`. -/
theorem claims : TheoryLayer.Fields.Claims where
  realsField := realsField
  complexField := complexField
  sumExistsUnique := sumExistsUnique

end TheoryLayer.Proofs.Fields
