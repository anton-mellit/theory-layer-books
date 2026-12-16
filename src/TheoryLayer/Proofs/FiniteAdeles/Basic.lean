import Mathlib
import TheoryLayer.Drafts.FiniteAdeles
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.NumberFields

/-!
# Finite adeles: integers, residue classes, compatible families

Untrusted proof code for the book `TheoryLayer.Drafts.FiniteAdeles`. Here `E` is a number field of the book, `O_E` its
ring of integers, and the facts below hold under any proofs of the claims of the books `Fields` and `Arithmetic`
(they are propositions).

* `intSubring hE`: `O_E` as a Mathlib `Subring N.C`; `exists_denominator`: every `a ∈ E` has a multiple `D a ∈ O_E`,
  `D ≥ 1` an integer; `eq_of_forall_coset`: if `w ∈ z + n O_E` for every `n ≥ 1`, then `w = z` (`⋂ₙ n O_E = 0`);
* residue classes `coset N E a n = a + n O_E`: membership (`mem_coset_iff`), the class is an equivalence relation
  (`mem_coset_self`, `coset_symm`, `coset_trans`, `coset_eq_of_mem`), it gets coarser along divisibility
  (`coset_mono`), and it is compatible with sums, negatives and (with denominators) products (`coset_add`,
  `coset_neg`, `coset_mul`); for a CM field, `image_conj_coset`: `conj (a + n O_E) = conj a + n O_E`;
* finite adeles: every residue class of an adele is non-empty (`adele_nonempty`), it is the class of any of its
  points (`adele_eq_coset`), the classes decrease along divisibility (`adele_mono`), and **two adeles with a common
  point in each residue class are equal** (`adele_ext`), the device by which the ring axioms are proved;
  `isFiniteAdele_of`: a compatible family of representatives gives an adele.
-/

noncomputable section

namespace TheoryLayer.Proofs.FiniteAdeles

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included image)
open TheoryLayer.UnitaryGroup (conj)
open TheoryLayer.Arithmetic (Divides)
open TheoryLayer.AlgebraicNumbers (toC)
open TheoryLayer.NumberFields (IsSubfield IsNumberField integers IsCMField)
open TheoryLayer.FiniteAdeles (Modulus coset IsCoset IsFiniteAdele FiniteAdele)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.Representations (complexEquiv)
open TheoryLayer.Proofs.AlgebraicNumbers (complexEquiv_toC complexEquiv_conj complexEquiv_injective)
open TheoryLayer.Proofs.UnitaryGroup1 (conj_conj conj_add)

variable {N : NumberSystem}

/-! ## Moduli -/

/-- The product of two moduli. -/
def Modulus.mul (n m : Modulus N) : Modulus N :=
  ⟨n.val * m.val, by
    have h1 : (0 : N.Z) < n.val := n.mem
    have h2 : (0 : N.Z) < m.val := m.mem
    exact mul_pos h1 h2⟩

/-- The modulus `1`. -/
def Modulus.one : Modulus N := ⟨1, show (0 : N.Z) < 1 from one_pos⟩

theorem divides_iff' (a b : N.Z) : Divides N a b ↔ ∃ k : N.Z, b = a * k := Iff.rfl

theorem divides_mul_right (n m : Modulus N) : Divides N n.val (Modulus.mul n m).val := ⟨m.val, rfl⟩

theorem divides_mul_left (n m : Modulus N) : Divides N m.val (Modulus.mul n m).val :=
  ⟨n.val, by show n.val * m.val = m.val * n.val; ring⟩

theorem divides_refl (n : N.Z) : Divides N n n := ⟨1, by show n = n * 1; ring⟩

theorem one_divides (n : N.Z) : Divides N 1 n := ⟨n, by show n = 1 * n; ring⟩

theorem divides_trans {a b c : N.Z} (h1 : Divides N a b) (h2 : Divides N b c) : Divides N a c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k * l, by show c = a * (k * l); rw [show c = b * l from hl, show b = a * k from hk]; ring⟩

theorem conj_toC (n : N.Z) : conj (toC N n) = toC N n := by
  apply TheoryLayer.Proofs.AlgebraicNumbers.complexEquiv_injective
  rw [complexEquiv_conj, complexEquiv_toC]
  simp

variable [TheoryLayer.Fields.Claims] [TheoryLayer.Arithmetic.Claims1]

/-! ## The integers in the book's `ℂ` -/

omit [TheoryLayer.Arithmetic.Claims1] in
theorem toC_eq_intCast (n : N.Z) : toC N n = ((intEquiv N.Z n : ℤ) : N.C) := by
  apply complexEquiv_injective
  rw [complexEquiv_toC, map_intCast]

omit [TheoryLayer.Arithmetic.Claims1] in
theorem toC_mul (m n : N.Z) : toC N (m * n) = toC N m * toC N n := by
  rw [toC_eq_intCast, toC_eq_intCast, toC_eq_intCast, map_mul, Int.cast_mul]

omit [TheoryLayer.Arithmetic.Claims1] in
theorem toC_one : toC N 1 = 1 := by
  rw [toC_eq_intCast, map_one, Int.cast_one]

omit [TheoryLayer.Arithmetic.Claims1] in
theorem toC_zero : toC N 0 = 0 := by
  rw [toC_eq_intCast, map_zero, Int.cast_zero]

/-! ## The ring of integers -/

section Integers

variable {E : Subset N.C} (hE : IsNumberField N E)
include hE

/-- **The ring of integers** `O_E` as a subring of Mathlib. -/
def intSubring : Subring N.C where
  carrier := {z | integers N E z}
  zero_mem' := by
    have h := (TheoryLayer.Proofs.NumberFields.integersSubring N E hE).1 0
    rwa [toC_zero] at h
  one_mem' := by
    have h := (TheoryLayer.Proofs.NumberFields.integersSubring N E hE).1 1
    rwa [toC_one] at h
  add_mem' := fun {a b} ha hb => ((TheoryLayer.Proofs.NumberFields.integersSubring N E hE).2.1 a b ha hb).1
  mul_mem' := fun {a b} ha hb => ((TheoryLayer.Proofs.NumberFields.integersSubring N E hE).2.1 a b ha hb).2
  neg_mem' := fun {a} ha => (TheoryLayer.Proofs.NumberFields.integersSubring N E hE).2.2 a ha

theorem mem_intSubring {z : N.C} : z ∈ intSubring hE ↔ integers N E z := Iff.rfl

theorem integers_zero : integers N E 0 := (intSubring hE).zero_mem
theorem integers_one : integers N E 1 := (intSubring hE).one_mem
theorem integers_add {a b : N.C} (ha : integers N E a) (hb : integers N E b) : integers N E (a + b) :=
  (intSubring hE).add_mem ha hb
theorem integers_mul {a b : N.C} (ha : integers N E a) (hb : integers N E b) : integers N E (a * b) :=
  (intSubring hE).mul_mem ha hb
theorem integers_neg {a : N.C} (ha : integers N E a) : integers N E (-a) := (intSubring hE).neg_mem ha
theorem integers_sub {a b : N.C} (ha : integers N E a) (hb : integers N E b) : integers N E (a - b) :=
  (intSubring hE).sub_mem ha hb
theorem integers_toC (n : N.Z) : integers N E (toC N n) :=
  (TheoryLayer.Proofs.NumberFields.integersSubring N E hE).1 n

omit hE in
theorem integers_mem {a : N.C} (ha : integers N E a) : E a := ha.1

/-- **Denominators**: every element `a` of a number field has a multiple `D a`, `D ≥ 1` an integer, in `O_E`. -/
theorem exists_denominator {a : N.C} (ha : E a) : ∃ D : N.Z, 0 < D ∧ integers N E (toC N D * a) := by
  have hS := hE.isSubfield
  have := TheoryLayer.Proofs.NumberFields.finiteDimensional N hE
  have hx : complexEquiv N a ∈ TheoryLayer.Proofs.NumberFields.field hS :=
    (TheoryLayer.Proofs.NumberFields.complexEquiv_mem_field hS a).2 ha
  have halg : IsAlgebraic ℚ (complexEquiv N a) := by
    have : IsAlgebraic ℚ (⟨_, hx⟩ : TheoryLayer.Proofs.NumberFields.field hS) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).1 this
  obtain ⟨D, hD0, hD⟩ :=
    TheoryLayer.Proofs.NumberFields.exists_pos_mul_isIntegral ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 halg)
  refine ⟨(D : N.Z), by exact_mod_cast hD0, (TheoryLayer.Proofs.NumberFields.mem_integers_iff E _).2
    ⟨hS.mul_mem _ _ (TheoryLayer.Proofs.NumberFields.toC_mem hS _) ha, ?_⟩⟩
  show IsIntegral ℤ (complexEquiv N (toC N D * a))
  rw [map_mul, complexEquiv_toC, map_natCast]
  exact_mod_cast hD

/-- **`⋂ₙ n O_E = 0`**: if `w ∈ z + n O_E` for every integer `n ≥ 1`, then `w = z`. -/
theorem eq_of_forall_coset {z w : N.C} (hz : E z) (hw : E w) (h : ∀ n : N.Z, 0 < n → coset N E z n w) :
    z = w := by
  have hS := hE.isSubfield
  have := TheoryLayer.Proofs.NumberFields.finiteDimensional N hE
  have hx : complexEquiv N (w - z) ∈ TheoryLayer.Proofs.NumberFields.field hS :=
    (TheoryLayer.Proofs.NumberFields.complexEquiv_mem_field hS _).2 (hS.add_mem _ _ hw (hS.neg_mem _ hz))
  have h0 := TheoryLayer.Proofs.NumberFields.eq_zero_of_forall_isIntegral_div _ hx fun n hn => by
    obtain ⟨b, hb, hwb⟩ := h (n : N.Z) (by exact_mod_cast hn)
    have hwb' : w = z + toC N n * b := hwb
    have h1 : w - z = toC N n * b := by rw [hwb']; ring
    rw [h1, map_mul, complexEquiv_toC, map_natCast]
    have hn' : ((n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show ((n : ℤ) : ℂ) * complexEquiv N b / (n : ℂ) = complexEquiv N b by
      push_cast at hn' ⊢; field_simp]
    exact ((TheoryLayer.Proofs.NumberFields.mem_integers_iff E b).1 hb).2
  rw [map_eq_zero_iff _ (complexEquiv N).injective, sub_eq_zero] at h0
  exact h0.symm

end Integers

/-! ## Residue classes -/

section Cosets

variable {E : Subset N.C}

theorem mem_coset_iff (a z : N.C) (n : N.Z) :
    coset N E a n z ↔ ∃ b, integers N E b ∧ z = a + toC N n * b := Iff.rfl

variable (hE : IsNumberField N E)
include hE

theorem mem_coset_self (a : N.C) (n : N.Z) : coset N E a n a :=
  ⟨0, integers_zero hE, by show a = a + toC N n * 0; ring⟩

theorem coset_symm {a z : N.C} {n : N.Z} (h : coset N E a n z) : coset N E z n a := by
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff a z n).1 h
  exact ⟨-b, integers_neg hE hb, by show a = a + toC N n * b + toC N n * -b; ring⟩

theorem coset_trans {a z w : N.C} {n : N.Z} (h1 : coset N E a n z) (h2 : coset N E z n w) : coset N E a n w := by
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff a z n).1 h1
  obtain ⟨c, hc, rfl⟩ := (mem_coset_iff _ w n).1 h2
  exact ⟨b + c, integers_add hE hb hc, by show a + toC N n * b + toC N n * c = a + toC N n * (b + c); ring⟩

/-- A residue class is the class of each of its points. -/
theorem coset_eq_of_mem {a z : N.C} {n : N.Z} (h : coset N E a n z) : coset N E z n = coset N E a n :=
  funext fun _ => propext ⟨fun hw => coset_trans hE h hw, fun hw => coset_trans hE (coset_symm hE h) hw⟩

/-- Residue classes modulo `m` lie in residue classes modulo every divisor `n` of `m`. -/
theorem coset_mono {a z : N.C} {n m : N.Z} (hnm : Divides N n m) (h : coset N E a m z) : coset N E a n z := by
  obtain ⟨k, hk⟩ := hnm
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff a z m).1 h
  refine ⟨toC N k * b, integers_mul hE (integers_toC hE k) hb, ?_⟩
  show a + toC N m * b = a + toC N n * (toC N k * b)
  rw [show m = n * k from hk, toC_mul]; ring

theorem coset_add {a a' b b' : N.C} {n : N.Z} (ha : coset N E a n a') (hb : coset N E b n b') :
    coset N E (a + b) n (a' + b') := by
  obtain ⟨c, hc, rfl⟩ := (mem_coset_iff a a' n).1 ha
  obtain ⟨d, hd, rfl⟩ := (mem_coset_iff b b' n).1 hb
  exact ⟨c + d, integers_add hE hc hd, by
    show a + toC N n * c + (b + toC N n * d) = a + b + toC N n * (c + d); ring⟩

theorem coset_neg {a a' : N.C} {n : N.Z} (ha : coset N E a n a') : coset N E (-a) n (-a') := by
  obtain ⟨c, hc, rfl⟩ := (mem_coset_iff a a' n).1 ha
  exact ⟨-c, integers_neg hE hc, by show -(a + toC N n * c) = -a + toC N n * -c; ring⟩

/-- **Products of residue classes, with denominators**: if `D a'` and `D b` are integral, then `a' ∈ a + nD O_E`
and `b' ∈ b + nD O_E` give `a' b' ∈ a b + n O_E`. -/
theorem coset_mul {a a' b b' : N.C} {n D : N.Z} (ha' : integers N E (toC N D * a'))
    (hb : integers N E (toC N D * b)) (ha : coset N E a (n * D) a') (hb' : coset N E b (n * D) b') :
    coset N E (a * b) n (a' * b') := by
  obtain ⟨c, hc, hac⟩ := (mem_coset_iff a a' _).1 ha
  obtain ⟨d, hd, hbd⟩ := (mem_coset_iff b b' _).1 hb'
  refine ⟨(toC N D * a') * d + c * (toC N D * b), integers_add hE (integers_mul hE ha' hd)
    (integers_mul hE hc hb), ?_⟩
  have e1 : a = a' - toC N (n * D) * c := by rw [hac]; ring
  show a' * b' = a * b + toC N n * (toC N D * a' * d + c * (toC N D * b))
  rw [hbd, e1, toC_mul]
  ring

/-- Products of residue classes of integral elements. -/
theorem coset_mul_integral {a a' b b' : N.C} {n : N.Z} (ha' : integers N E a') (hb : integers N E b)
    (ha : coset N E a n a') (hb' : coset N E b n b') : coset N E (a * b) n (a' * b') := by
  refine coset_mul hE (D := 1) ?_ ?_ ?_ ?_
  · rwa [toC_one, one_mul]
  · rwa [toC_one, one_mul]
  · rwa [mul_one]
  · rwa [mul_one]

/-- Points of residue classes of `E` lie in `E`. -/
theorem mem_of_coset {a z : N.C} {n : N.Z} (ha : E a) (h : coset N E a n z) : E z := by
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff a z n).1 h
  have hS := hE.isSubfield
  exact hS.add_mem _ _ ha (hS.mul_mem _ _ (TheoryLayer.Proofs.NumberFields.toC_mem hS n) (integers_mem hb))

omit hE in
/-- **Conjugation of residue classes**: for a CM field, `conj (a + n O_E) = conj a + n O_E`. -/
theorem image_conj_coset (hconj : ∀ z, integers N E z → integers N E (conj z)) (a : N.C) (n : N.Z) :
    image conj (coset N E a n) = coset N E (conj a) n := by
  funext z
  apply propext
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (mem_coset_iff a w n).1 hw
    refine ⟨conj b, hconj b hb, ?_⟩
    show conj (a + toC N n * b) = conj a + toC N n * conj b
    rw [conj_add, TheoryLayer.Proofs.UnitaryGroup1.conj_mul, conj_toC]
  · intro hz
    obtain ⟨b, hb, rfl⟩ := (mem_coset_iff _ z n).1 hz
    refine ⟨a + toC N n * conj b, ⟨conj b, hconj b hb, rfl⟩, ?_⟩
    show conj (a + toC N n * conj b) = conj a + toC N n * b
    rw [conj_add, TheoryLayer.Proofs.UnitaryGroup1.conj_mul, conj_toC, conj_conj]

end Cosets

/-! ## Finite adeles -/

section Adeles

variable {E : Subset N.C}

theorem isCoset_iff (n : N.Z) (C : Subset N.C) : IsCoset N E n C ↔ ∃ a, E a ∧ C = coset N E a n := Iff.rfl

variable (hE : IsNumberField N E)
include hE

/-- Every residue class of an adele has a point, which lies in `E`. -/
theorem adele_nonempty (x : FiniteAdele N E) (n : Modulus N) : ∃ a, E a ∧ x.val n a := by
  obtain ⟨a, ha, h⟩ := x.mem.1 n
  exact ⟨a, ha, h ▸ mem_coset_self hE a n.val⟩

/-- A residue class of an adele is the class of each of its points. -/
theorem adele_eq_coset (x : FiniteAdele N E) (n : Modulus N) {a : N.C} (ha : x.val n a) :
    x.val n = coset N E a n.val := by
  obtain ⟨b, -, h⟩ := x.mem.1 n
  rw [h] at ha ⊢
  exact (coset_eq_of_mem hE ha).symm

/-- Two points of a residue class of an adele are congruent. -/
theorem adele_coset (x : FiniteAdele N E) (n : Modulus N) {a b : N.C} (ha : x.val n a) (hb : x.val n b) :
    coset N E a n.val b := by
  rw [adele_eq_coset hE x n ha] at hb
  exact hb

/-- The points of the residue classes of an adele lie in `E`. -/
theorem adele_mem (x : FiniteAdele N E) (n : Modulus N) {a : N.C} (ha : x.val n a) : E a := by
  obtain ⟨b, hb, h⟩ := x.mem.1 n
  rw [h] at ha
  exact mem_of_coset hE hb ha

omit hE in
/-- The residue classes of an adele decrease along divisibility. -/
theorem adele_mono (x : FiniteAdele N E) {n m : Modulus N} (h : Divides N n.val m.val) {a : N.C}
    (ha : x.val m a) : x.val n a :=
  x.mem.2 n m h a ha

/-- **Two adeles with a common point in each residue class are equal.** -/
theorem adele_ext {x y : FiniteAdele N E} (h : ∀ n : Modulus N, ∃ a, x.val n a ∧ y.val n a) : x = y := by
  apply TheoryLayer.Proofs.Fields.Elem.ext'
  funext n
  obtain ⟨a, hx, hy⟩ := h n
  rw [adele_eq_coset hE x n hx, adele_eq_coset hE y n hy]

/-- **A compatible family of representatives gives an adele**: if `r m ∈ r n + n O_E` whenever `n` divides `m`, the
classes `r n + n O_E` form a finite adele. -/
theorem isFiniteAdele_of (r : Modulus N → N.C) (hr : ∀ n, E (r n))
    (hc : ∀ n m : Modulus N, Divides N n.val m.val → coset N E (r n) n.val (r m)) :
    IsFiniteAdele N E fun n => coset N E (r n) n.val := by
  refine ⟨fun n => ⟨r n, hr n, rfl⟩, fun n m hnm z hz => ?_⟩
  show coset N E (r n) n.val z
  exact coset_trans hE (hc n m hnm) (coset_mono hE hnm hz)

/-- **Denominators of adeles**: for an adele `x` there is an integer `D ≥ 1` with `D a ∈ O_E` for all points `a` of
all residue classes of `x`. -/
theorem adele_exists_denominator (x : FiniteAdele N E) :
    ∃ D : Modulus N, ∀ (n : Modulus N) (a : N.C), x.val n a → integers N E (toC N D.val * a) := by
  obtain ⟨a₁, ha₁, hx₁⟩ := adele_nonempty hE x Modulus.one
  obtain ⟨D, hD0, hD⟩ := exists_denominator hE ha₁
  refine ⟨⟨D, hD0⟩, fun n a ha => ?_⟩
  have h1 : x.val Modulus.one a := adele_mono x (one_divides n.val) ha
  obtain ⟨b, hb, hab⟩ := (mem_coset_iff a₁ a 1).1 (adele_coset hE x Modulus.one hx₁ h1)
  show integers N E (toC N D * a)
  rw [hab, toC_one, one_mul, mul_add]
  exact integers_add hE hD (integers_mul hE (integers_toC hE D) hb)

end Adeles

end TheoryLayer.Proofs.FiniteAdeles
