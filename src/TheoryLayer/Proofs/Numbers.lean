import Mathlib
import TheoryLayer.Books.Numbers

/-!
# Proofs for the book `TheoryLayer.Books.Numbers`

Untrusted proof code. A type with the book's ordered-ring axioms gets Mathlib's structures `CommRing`, `LinearOrder`
and `IsStrictOrderedRing`, with the same operations (scoped instances, active only in the namespace
`TheoryLayer.Proofs.Numbers`). Every model of the book's integers is isomorphic to `ℤ`, every model of the book's
real numbers is isomorphic to `ℝ`, a number system exists, and the claims of the book hold.
-/

noncomputable section

namespace TheoryLayer.Proofs.Numbers

open TheoryLayer.Numbers (Arithmetic IsOrderedRing OrderedRing IsIntegers Integers IsReals Reals NumberSystem)

/-! ## The book's ordered rings as Mathlib ordered rings -/

section

variable {A : Type} [Arithmetic A] [TheoryLayer.Numbers.Order A]

/-- The book's ordered ring as a commutative ring of Mathlib, with the same operations. -/
@[reducible] def commRing (h : IsOrderedRing A) : CommRing A :=
  letI : Zero A := ⟨Arithmetic.zero⟩
  letI : One A := ⟨Arithmetic.one⟩
  letI : Add A := ⟨Arithmetic.add⟩
  letI : Mul A := ⟨Arithmetic.mul⟩
  letI : Neg A := ⟨Arithmetic.neg⟩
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

/-- The book's order as a linear order of Mathlib: `a < b` is `Order.lt a b` and `a ≤ b` is `a < b ∨ a = b`. -/
@[reducible] noncomputable def linearOrder (h : IsOrderedRing A) : LinearOrder A where
  lt a b := TheoryLayer.Numbers.Order.lt a b
  le a b := TheoryLayer.Numbers.Order.lt a b ∨ a = b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h1 | rfl
    · rcases hbc with h' | rfl
      · exact Or.inl (h.lt_trans _ _ _ h1 h')
      · exact Or.inl h1
    · exact hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro h1
      refine ⟨Or.inl h1, ?_⟩
      rintro (h' | rfl)
      · exact h.lt_irrefl _ (h.lt_trans _ _ _ h1 h')
      · exact h.lt_irrefl _ h1
    · rintro ⟨h1 | rfl, h'⟩
      · exact h1
      · exact absurd (Or.inr rfl) h'
  le_antisymm a b hab hba := by
    rcases hab with h1 | rfl
    · rcases hba with h' | rfl
      · exact absurd (h.lt_trans _ _ _ h1 h') (h.lt_irrefl _)
      · rfl
    · rfl
  le_total a b := by
    rcases h.lt_total a b with h1 | rfl | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h1)
  toDecidableLE := Classical.decRel _

/-- With the structures `commRing h` and `linearOrder h`, the book's ordered ring is a strict ordered ring of
Mathlib. -/
theorem isStrictOrderedRing (h : IsOrderedRing A) :
    letI := commRing h; letI := linearOrder h; IsStrictOrderedRing A := by
  let _ := commRing h
  let _ := linearOrder h
  have : IsOrderedAddMonoid A :=
    { add_le_add_left := fun a b hab c => by
        rcases hab with h1 | rfl
        · exact Or.inl (h.add_lt_add a b c h1)
        · exact le_rfl }
  have : ZeroLEOneClass A := ⟨Or.inl h.zero_lt_one⟩
  have : Nontrivial A :=
    ⟨⟨0, 1, fun h01 => h.lt_irrefl (0 : A) (by
      have h1 : TheoryLayer.Numbers.Order.lt (0 : A) 1 := h.zero_lt_one
      rw [← h01] at h1; exact h1)⟩⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb => h.mul_pos a b ha hb

/-- The statement `IsOrderedRing A` in the form of an assumption, for the instances below. It holds for the book's
`OrderedRing`, `Integers` and `Reals`. -/
class HasOrderedRing (A : Type) [Arithmetic A] [TheoryLayer.Numbers.Order A] : Prop where
  out : IsOrderedRing A

end

instance (priority := 50) {A : Type} [OrderedRing A] : HasOrderedRing A := ⟨OrderedRing.isOrderedRing⟩
instance (priority := 50) {Z : Type} [Integers Z] : HasOrderedRing Z := ⟨Integers.isIntegers.isOrderedRing⟩
instance (priority := 50) {R : Type} [Reals R] : HasOrderedRing R := ⟨Reals.isReals.isOrderedRing⟩

section

variable {A : Type} [Arithmetic A] [TheoryLayer.Numbers.Order A] [HasOrderedRing A]

scoped instance (priority := 50) : CommRing A := commRing HasOrderedRing.out
noncomputable scoped instance (priority := 50) : LinearOrder A := linearOrder HasOrderedRing.out
scoped instance (priority := 50) : IsStrictOrderedRing A := isStrictOrderedRing HasOrderedRing.out

theorem add_def (a b : A) : Arithmetic.add a b = a + b := rfl
theorem mul_def (a b : A) : Arithmetic.mul a b = a * b := rfl
theorem neg_def (a : A) : Arithmetic.neg a = -a := rfl
theorem zero_def : (Arithmetic.zero : A) = 0 := rfl
theorem one_def : (Arithmetic.one : A) = 1 := rfl
theorem lt_def (a b : A) : TheoryLayer.Numbers.Order.lt a b ↔ a < b := Iff.rfl
theorem le_def (a b : A) : (TheoryLayer.Numbers.Order.lt a b ∨ a = b) ↔ a ≤ b := Iff.rfl

end

/-! ## The integers -/

/-- In a model of the integers there is nothing between `0` and `1`. -/
theorem one_le_of_pos {Z : Type} [Integers Z] (x : Z) (h0 : 0 < x) : 1 ≤ x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, ⟨hm0, hm1⟩, hmin⟩ :=
    Integers.isIntegers.wellOrdered (fun y : Z => 0 < y ∧ y < 1) ⟨x, h0, hlt⟩ (fun n hn => hn.1)
  have h : m ≤ m * m := hmin (m * m) ⟨mul_pos hm0 hm0, by nlinarith⟩
  nlinarith

/-- Every non-negative element of a model of the integers is a natural number. -/
theorem exists_natCast_of_nonneg {Z : Type} [Integers Z] (n : Z) (h : 0 ≤ n) : ∃ k : ℕ, n = (k : Z) := by
  by_contra hne
  have hpos : 0 < n := lt_of_le_of_ne h (fun h0 => hne ⟨0, by rw [← h0, Nat.cast_zero]⟩)
  obtain ⟨m, ⟨hm0, hm⟩, hmin⟩ :=
    Integers.isIntegers.wellOrdered (fun y : Z => 0 < y ∧ ¬ ∃ k : ℕ, y = (k : Z)) ⟨n, hpos, hne⟩ (fun n hn => hn.1)
  have h1 : 1 ≤ m := one_le_of_pos m hm0
  rcases eq_or_lt_of_le h1 with h1 | h1
  · exact hm ⟨1, by rw [← h1, Nat.cast_one]⟩
  · have hk : ∃ k : ℕ, m - 1 = (k : Z) := by
      by_contra hk
      have : m ≤ m - 1 := hmin (m - 1) ⟨sub_pos.2 h1, hk⟩
      linarith
    obtain ⟨k, hk⟩ := hk
    exact hm ⟨k + 1, by push_cast; rw [← hk]; ring⟩

/-- Every element of a model of the integers is an integer. -/
theorem exists_intCast {Z : Type} [Integers Z] (n : Z) : ∃ k : ℤ, n = (k : Z) := by
  rcases le_total 0 n with h | h
  · obtain ⟨k, hk⟩ := exists_natCast_of_nonneg n h
    exact ⟨k, by rw [hk, Int.cast_natCast]⟩
  · obtain ⟨k, hk⟩ := exists_natCast_of_nonneg (-n) (neg_nonneg.2 h)
    exact ⟨-(k : ℤ), by rw [Int.cast_neg, Int.cast_natCast, ← hk, neg_neg]⟩

/-- A model of the integers is isomorphic to `ℤ`, as an ordered ring. -/
noncomputable def intEquiv (Z : Type) [Integers Z] : Z ≃+*o ℤ :=
  OrderRingIso.symm
    { RingEquiv.ofBijective (Int.castRingHom Z)
        ⟨Int.cast_injective, fun n => (exists_intCast n).imp fun _ hk => hk.symm⟩ with
      map_le_map_iff' := fun {_ _} => Int.cast_le }

theorem intEquiv_symm_apply (Z : Type) [Integers Z] (k : ℤ) : (intEquiv Z).symm k = (k : Z) := rfl

theorem intEquiv_intCast (Z : Type) [Integers Z] (k : ℤ) : intEquiv Z (k : Z) = k :=
  map_intCast (intEquiv Z) k

/-- An additive map between ordered rings which sends `1` to `1` sends every integer to itself. -/
theorem additive_intCast {A B : Type} [AddGroupWithOne A] [AddGroupWithOne B] (f : A → B) (h1 : f 1 = 1)
    (hadd : ∀ a b, f (a + b) = f a + f b) (k : ℤ) : f (k : A) = (k : B) := by
  have h : (AddMonoidHom.mk' f hadd).comp (Int.castAddHom A) = Int.castAddHom B :=
    AddMonoidHom.ext_int (by simpa using h1)
  exact DFunLike.congr_fun h k

/-! ## The real numbers -/

section RealField

variable {R : Type} [Reals R]

/-- A model of the real numbers as a field of Mathlib, extending the ring structure `commRing`; the inverse is
chosen. -/
@[reducible] noncomputable def field : Field R where
  __ := (inferInstance : CommRing R)
  inv a := if h : a = 0 then 0 else Classical.choose (Reals.isReals.exists_inv a h)
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_inv_cancel a h := by
    show a * (if h : a = 0 then 0 else Classical.choose (Reals.isReals.exists_inv a h)) = 1
    rw [dite_eq_right h]; exact Classical.choose_spec (Reals.isReals.exists_inv a h)
  inv_zero := dite_eq_left rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- In a model of the real numbers, every non-empty set bounded above has a least upper bound. -/
theorem exists_isLUB (S : Set R) (hne : S.Nonempty) (hb : BddAbove S) : ∃ c, IsLUB S c := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, h1, h2⟩ := Reals.isReals.complete (fun x => x ∈ S) hne ⟨b, fun x hx => hb hx⟩
  exact ⟨c, fun x hx => h1 x hx, fun b hb => h2 b (fun x hx => hb hx)⟩

/-- A model of the real numbers is Archimedean. -/
theorem exists_nat_ge' (x : R) : ∃ n : ℕ, x ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := exists_isLUB (Set.range (Nat.cast : ℕ → R)) ⟨0, 0, Nat.cast_zero⟩
    ⟨x, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩
  have h1 : ¬ (c - 1) ∈ upperBounds (Set.range (Nat.cast : ℕ → R)) := fun hu => by
    have := hc.2 hu; linarith
  have h2 : ∃ n : ℕ, c - 1 < n := by
    by_contra h2
    push Not at h2
    exact h1 (by rintro _ ⟨n, rfl⟩; exact h2 n)
  obtain ⟨n, hn⟩ := h2
  have h3 : ((n + 1 : ℕ) : R) ≤ c := hc.1 ⟨n + 1, rfl⟩
  push_cast at h3
  linarith

attribute [local instance] field

theorem archimedean : Archimedean R := archimedean_iff_nat_le.2 exists_nat_ge'

attribute [local instance] archimedean

open ConditionallyCompleteLinearOrderedField in
theorem inducedOrderRingHom_strictMono : StrictMono (inducedOrderRingHom R ℝ) :=
  (OrderHomClass.mono (inducedOrderRingHom R ℝ)).strictMono_of_injective
    (inducedOrderRingHom R ℝ : R →+* ℝ).injective

open ConditionallyCompleteLinearOrderedField in
theorem inducedOrderRingHom_surjective : Function.Surjective (inducedOrderRingHom R ℝ) := by
  have hmono : StrictMono (inducedOrderRingHom R ℝ) := inducedOrderRingHom_strictMono
  have hq : ∀ q : ℚ, inducedOrderRingHom R ℝ (q : R) = q := fun q => map_ratCast _ q
  intro y
  obtain ⟨c, hc⟩ := exists_isLUB {x : R | inducedOrderRingHom R ℝ x ≤ y}
    (by
      obtain ⟨q, hqy⟩ := exists_rat_lt y
      exact ⟨q, by show _ ≤ y; rw [hq]; exact hqy.le⟩)
    (by
      obtain ⟨q, hqy⟩ := exists_rat_gt y
      refine ⟨q, fun x hx => ?_⟩
      have hx' : inducedOrderRingHom R ℝ x ≤ y := hx
      exact (hmono.lt_iff_lt.1 (by rw [hq]; exact lt_of_le_of_lt hx' hqy)).le)
  refine ⟨c, le_antisymm ?_ ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hub : (q : R) ∈ upperBounds {x : R | inducedOrderRingHom R ℝ x ≤ y} := fun x hx => by
      have hx' : inducedOrderRingHom R ℝ x ≤ y := hx
      exact (hmono.lt_iff_lt.1 (by rw [hq]; exact lt_of_le_of_lt hx' hq1)).le
    have h3 := hmono.monotone (hc.2 hub)
    rw [hq] at h3
    exact absurd hq2 (not_lt.2 h3)
  · by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hmem : (q : R) ∈ {x : R | inducedOrderRingHom R ℝ x ≤ y} := by
      show _ ≤ y; rw [hq]; exact hq2.le
    have h3 := hmono.monotone (hc.1 hmem)
    rw [hq] at h3
    exact absurd hq1 (not_lt.2 h3)

open ConditionallyCompleteLinearOrderedField in
/-- A model of the real numbers is isomorphic to `ℝ` (stated with the field structure `field`). -/
noncomputable def realEquivAux : R ≃+*o ℝ :=
  { RingEquiv.ofBijective (inducedOrderRingHom R ℝ : R →+* ℝ)
      ⟨(inducedOrderRingHom R ℝ : R →+* ℝ).injective, inducedOrderRingHom_surjective⟩ with
    map_le_map_iff' := fun {_ _} => inducedOrderRingHom_strictMono.le_iff_le }

end RealField

/-- A model of the real numbers is isomorphic to `ℝ`, as an ordered ring. -/
noncomputable def realEquiv (R : Type) [Reals R] : R ≃+*o ℝ := realEquivAux

/-! ## A number system exists -/

/-- The operations of Mathlib's `ℤ`, as the book's `Arithmetic`. -/
@[instance_reducible] def intArithmetic : Arithmetic ℤ where
  zero := 0
  one := 1
  add a b := a + b
  neg a := -a
  mul a b := a * b

/-- The order of Mathlib's `ℤ`, as the book's `Order`. -/
@[instance_reducible] def intOrder : TheoryLayer.Numbers.Order ℤ where
  lt a b := a < b

/-- Mathlib's `ℤ` satisfies the book's axioms. -/
theorem intIsIntegers : @IsIntegers ℤ intArithmetic intOrder :=
  letI := intArithmetic
  letI := intOrder
  { isOrderedRing :=
      { add_assoc := add_assoc
        add_comm := add_comm
        add_zero := add_zero
        add_neg := add_neg_cancel
        mul_assoc := mul_assoc
        mul_comm := mul_comm
        mul_one := mul_one
        mul_add := mul_add
        lt_irrefl := lt_irrefl
        lt_trans := fun _ _ _ => lt_trans
        lt_total := lt_trichotomy
        add_lt_add := fun a b c h => Int.add_lt_add_right h c
        mul_pos := fun _ _ => mul_pos
        zero_lt_one := Int.one_pos }
    wellOrdered := fun S hne hpos => by
      obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := S) ⟨0, fun z hz => le_of_lt (hpos z hz)⟩ hne
      exact ⟨m, hm, fun n hn => lt_or_eq_of_le (hmin n hn)⟩ }

/-- Mathlib's `ℤ` is a model of the book's integers. -/
@[instance_reducible] def intIntegers : Integers ℤ :=
  @Integers.mk ℤ intArithmetic intOrder intIsIntegers

/-- The operations of Mathlib's `ℝ`, as the book's `Arithmetic`. -/
@[instance_reducible] noncomputable def realArithmetic : Arithmetic ℝ where
  zero := 0
  one := 1
  add a b := a + b
  neg a := -a
  mul a b := a * b

/-- The order of Mathlib's `ℝ`, as the book's `Order`. -/
@[instance_reducible] noncomputable def realOrder : TheoryLayer.Numbers.Order ℝ where
  lt a b := a < b

/-- Mathlib's `ℝ` satisfies the book's axioms. -/
theorem realIsReals : @IsReals ℝ realArithmetic realOrder :=
  letI := realArithmetic
  letI := realOrder
  { isOrderedRing :=
      { add_assoc := add_assoc
        add_comm := add_comm
        add_zero := add_zero
        add_neg := add_neg_cancel
        mul_assoc := mul_assoc
        mul_comm := mul_comm
        mul_one := mul_one
        mul_add := mul_add
        lt_irrefl := lt_irrefl
        lt_trans := fun _ _ _ => lt_trans
        lt_total := lt_trichotomy
        add_lt_add := fun a b c h => add_lt_add_left h c
        mul_pos := fun _ _ => mul_pos
        zero_lt_one := one_pos }
    exists_inv := fun a h => ⟨a⁻¹, mul_inv_cancel₀ h⟩
    complete := fun S hne hb => by
      obtain ⟨b, hb⟩ := hb
      have hlub : IsLUB {x | S x} (sSup {x | S x}) :=
        Real.isLUB_sSup hne ⟨b, fun x hx => le_of_lt_or_eq (hb x hx)⟩
      exact ⟨_, fun x hx => lt_or_eq_of_le (hlub.1 hx),
        fun b hb => lt_or_eq_of_le (hlub.2 fun x hx => le_of_lt_or_eq (hb x hx))⟩ }

/-- Mathlib's `ℝ` is a model of the book's real numbers. -/
@[instance_reducible] noncomputable def realReals : Reals ℝ :=
  @Reals.mk ℝ realArithmetic realOrder realIsReals

/-- The number system of Mathlib: `ℤ`, `ℝ` and the canonical inclusion. -/
noncomputable def mathlibNumberSystem : NumberSystem :=
  @NumberSystem.mk ℤ ℝ intIntegers realReals (fun n => (n : ℝ)) Int.cast_one Int.cast_add

theorem numbersExist : Nonempty NumberSystem := ⟨mathlibNumberSystem⟩

/-! ## Uniqueness -/

/-- The inclusion of a number system is the canonical map. -/
theorem cast_intCast (N : NumberSystem) (k : ℤ) : N.cast (k : N.Z) = (k : N.R) :=
  additive_intCast N.cast N.cast_one N.cast_add k

theorem integersUnique (N N' : NumberSystem) : TheoryLayer.Numbers.IntegersUnique N N' := by
  have hf : ∀ k : ℤ, ((Classical.choose (exists_intCast (k : N.Z)) : ℤ) : N'.Z) = (k : N'.Z) := fun k => by
    have h := Classical.choose_spec (exists_intCast (k : N.Z))
    rw [← Int.cast_inj.1 h]
  refine ⟨fun n => ((Classical.choose (exists_intCast n) : ℤ) : N'.Z), ⟨?_, ?_, ?_⟩, fun g hg => ?_⟩
  · show ((Classical.choose (exists_intCast (1 : N.Z)) : ℤ) : N'.Z) = 1
    have := hf 1
    rw [Int.cast_one, Int.cast_one] at this
    exact this
  · intro a b
    obtain ⟨ka, rfl⟩ := exists_intCast a
    obtain ⟨kb, rfl⟩ := exists_intCast b
    show ((Classical.choose (exists_intCast ((ka : N.Z) + (kb : N.Z))) : ℤ) : N'.Z) =
      ((Classical.choose (exists_intCast (ka : N.Z)) : ℤ) : N'.Z) +
        ((Classical.choose (exists_intCast (kb : N.Z)) : ℤ) : N'.Z)
    rw [← Int.cast_add, hf, hf, hf, Int.cast_add]
  · intro a b
    obtain ⟨ka, rfl⟩ := exists_intCast a
    obtain ⟨kb, rfl⟩ := exists_intCast b
    show ((Classical.choose (exists_intCast ((ka : N.Z) * (kb : N.Z))) : ℤ) : N'.Z) =
      ((Classical.choose (exists_intCast (ka : N.Z)) : ℤ) : N'.Z) *
        ((Classical.choose (exists_intCast (kb : N.Z)) : ℤ) : N'.Z)
    rw [← Int.cast_mul, hf, hf, hf, Int.cast_mul]
  · funext n
    obtain ⟨k, rfl⟩ := exists_intCast n
    show g (k : N.Z) = ((Classical.choose (exists_intCast (k : N.Z)) : ℤ) : N'.Z)
    rw [hf, additive_intCast g hg.1 hg.2.1]

theorem realsUnique (N N' : NumberSystem) : TheoryLayer.Numbers.RealsUnique N N' := by
  refine ⟨fun x => (realEquiv N'.R).symm (realEquiv N.R x), ⟨?_, ?_, ?_⟩, fun g hg => ?_⟩
  · show (realEquiv N'.R).symm (realEquiv N.R 1) = 1
    rw [map_one, map_one]
  · intro a b
    show (realEquiv N'.R).symm (realEquiv N.R (a + b)) = _ + _
    rw [map_add, map_add]
  · intro a b
    show (realEquiv N'.R).symm (realEquiv N.R (a * b)) = _ * _
    rw [map_mul, map_mul]
  · obtain ⟨h1, hadd, hmul⟩ := hg
    have h0 : g 0 = 0 := by
      have h : g (0 + 0) = g 0 + g 0 := hadd 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    let G : N.R →+* N'.R :=
      { toFun := g, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd }
    have h : ((realEquiv N'.R : N'.R →+* ℝ).comp (G.comp ((realEquiv N.R).symm : ℝ →+* N.R))) = RingHom.id ℝ :=
      Subsingleton.elim _ _
    funext x
    have h2 : realEquiv N'.R (g ((realEquiv N.R).symm (realEquiv N.R x))) = realEquiv N.R x :=
      DFunLike.congr_fun h (realEquiv N.R x)
    rw [OrderRingIso.symm_apply_apply] at h2
    show g x = (realEquiv N'.R).symm (realEquiv N.R x)
    rw [← h2, OrderRingIso.symm_apply_apply]

theorem castUnique (N : NumberSystem) : TheoryLayer.Numbers.CastUnique N := by
  intro f h1 hadd
  funext n
  obtain ⟨k, rfl⟩ := exists_intCast n
  rw [cast_intCast, additive_intCast f h1 hadd]

/-- The claims of the book `TheoryLayer.Books.Numbers`. -/
theorem claims : TheoryLayer.Numbers.Claims where
  numbersExist := numbersExist
  integersUnique := integersUnique
  realsUnique := realsUnique
  castUnique := castUnique

end TheoryLayer.Proofs.Numbers
