import Mathlib
import TheoryLayer.Drafts.FiniteAdeles
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.NumberFields
import TheoryLayer.Proofs.FiniteAdeles.Basic

/-!
# Finite adeles: the first claims (the operations exist and are unique)

Untrusted proof code for the book `TheoryLayer.Drafts.FiniteAdeles`. Each operation is built from chosen points `pt`
of the residue classes, by `isFiniteAdele_of`:

* `x + y` has the classes `(a_n + b_n) + n O_E`, `-x` the classes `-a_n + n O_E`, with `a_n ∈ x n`, `b_n ∈ y n`;
* `x y` has the classes `a b + n O_E` with `a ∈ x (n D)`, `b ∈ y (n D)`, where `D a ∈ O_E` for all points `a` of
  `x` and `y` (`adele_exists_denominator`), so that `M = n D` works in the book's property `IsAdeleProduct`
  (`coset_mul`);
* the conjugate of an adele of a CM field has the classes `conj (x n) = conj a_n + n O_E` (`image_conj_coset`).

Uniqueness: two adeles with the property have a common point in each residue class (`adele_ext`).
-/

noncomputable section

namespace TheoryLayer.Proofs.FiniteAdeles

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included image)
open TheoryLayer.UnitaryGroup (conj)
open TheoryLayer.Arithmetic (Divides)
open TheoryLayer.AlgebraicNumbers (toC)
open TheoryLayer.NumberFields (IsSubfield IsNumberField integers IsCMField NumberField CMField)
open TheoryLayer.FiniteAdeles (Modulus coset IsCoset IsFiniteAdele FiniteAdele IsAdeleSum IsAdeleNeg IsAdeleProduct)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields

variable [TheoryLayer.Fields.Claims] [TheoryLayer.Arithmetic.Claims1] {N : NumberSystem}

section Points

variable {E : Subset N.C} (hE : IsNumberField N E)

/-- A point of the residue class `x n` of an adele. -/
noncomputable def pt (x : FiniteAdele N E) (n : Modulus N) : N.C := Classical.choose (adele_nonempty hE x n)

theorem pt_mem (x : FiniteAdele N E) (n : Modulus N) : x.val n (pt hE x n) :=
  (Classical.choose_spec (adele_nonempty hE x n)).2

theorem pt_E (x : FiniteAdele N E) (n : Modulus N) : E (pt hE x n) :=
  (Classical.choose_spec (adele_nonempty hE x n)).1

/-- The point chosen in `x m` lies in `x n` when `n` divides `m`, so it is congruent to the point chosen there. -/
theorem pt_coset (x : FiniteAdele N E) {n m : Modulus N} (h : Divides N n.val m.val) :
    coset N E (pt hE x n) n.val (pt hE x m) :=
  adele_coset hE x n (pt_mem hE x n) (adele_mono x h (pt_mem hE x m))

end Points

/-! ## The diagonal embedding -/

section

variable (N)

theorem adeleOfIsAdele : TheoryLayer.FiniteAdeles.AdeleOfIsAdele N := by
  intro E hE z hz
  exact isFiniteAdele_of hE.isNumberField (fun _ => z) (fun _ => hz)
    (fun n _ _ => mem_coset_self hE.isNumberField z n.val)

/-! ## Sums and negatives -/

theorem adeleSumExistsUnique : TheoryLayer.FiniteAdeles.AdeleSumExistsUnique N := by
  intro E hE' x y
  have hE := hE'.isNumberField
  let r : Modulus N → N.C := fun n => pt hE x n + pt hE y n
  have hs : IsFiniteAdele N E fun n => coset N E (r n) n.val :=
    isFiniteAdele_of hE r (fun n => hE.isSubfield.add_mem _ _ (pt_E hE x n) (pt_E hE y n))
      (fun _ _ hnm => coset_add hE (pt_coset hE x hnm) (pt_coset hE y hnm))
  refine ⟨⟨_, hs⟩, fun n a b ha hb => ?_, fun s hs' => ?_⟩
  · exact coset_add hE (adele_coset hE x n (pt_mem hE x n) ha) (adele_coset hE y n (pt_mem hE y n) hb)
  · refine adele_ext hE fun n => ⟨r n, hs' n _ _ (pt_mem hE x n) (pt_mem hE y n), mem_coset_self hE _ _⟩

theorem adeleNegExistsUnique : TheoryLayer.FiniteAdeles.AdeleNegExistsUnique N := by
  intro E hE' x
  have hE := hE'.isNumberField
  let r : Modulus N → N.C := fun n => -pt hE x n
  have hs : IsFiniteAdele N E fun n => coset N E (r n) n.val :=
    isFiniteAdele_of hE r (fun n => hE.isSubfield.neg_mem _ (pt_E hE x n))
      (fun _ _ hnm => coset_neg hE (pt_coset hE x hnm))
  refine ⟨⟨_, hs⟩, fun n a ha => ?_, fun s hs' => ?_⟩
  · exact coset_neg hE (adele_coset hE x n (pt_mem hE x n) ha)
  · refine adele_ext hE fun n => ⟨r n, hs' n _ (pt_mem hE x n), mem_coset_self hE _ _⟩

/-! ## Products -/

/-- A common denominator of two adeles. -/
theorem exists_common_denominator {E : Subset N.C} (hE : IsNumberField N E) (x y : FiniteAdele N E) :
    ∃ D : Modulus N, (∀ (n : Modulus N) (a : N.C), x.val n a → integers N E (toC N D.val * a)) ∧
      ∀ (n : Modulus N) (a : N.C), y.val n a → integers N E (toC N D.val * a) := by
  obtain ⟨Dx, hDx⟩ := adele_exists_denominator hE x
  obtain ⟨Dy, hDy⟩ := adele_exists_denominator hE y
  refine ⟨Modulus.mul Dx Dy, fun n a ha => ?_, fun n a ha => ?_⟩
  · have h := integers_mul hE (integers_toC hE Dy.val) (hDx n a ha)
    show integers N E (toC N (Dx.val * Dy.val) * a)
    rw [toC_mul, mul_comm (toC N Dx.val), mul_assoc]
    exact h
  · have h := integers_mul hE (integers_toC hE Dx.val) (hDy n a ha)
    show integers N E (toC N (Dx.val * Dy.val) * a)
    rw [toC_mul, mul_assoc]
    exact h

theorem adeleProductExistsUnique : TheoryLayer.FiniteAdeles.AdeleProductExistsUnique N := by
  intro E hE' x y
  have hE := hE'.isNumberField
  obtain ⟨D, hDx, hDy⟩ := exists_common_denominator N hE x y
  let r : Modulus N → N.C := fun n => pt hE x (Modulus.mul n D) * pt hE y (Modulus.mul n D)
  have hdvd : ∀ n m : Modulus N, Divides N n.val m.val →
      Divides N (Modulus.mul n D).val (Modulus.mul m D).val := fun n m ⟨k, hk⟩ =>
    ⟨k, by show m.val * D.val = n.val * D.val * k; rw [show m.val = n.val * k from hk]; ring⟩
  have hs : IsFiniteAdele N E fun n => coset N E (r n) n.val :=
    isFiniteAdele_of hE r (fun n => hE.isSubfield.mul_mem _ _ (pt_E hE x _) (pt_E hE y _))
      (fun n m hnm => coset_mul hE (hDx _ _ (pt_mem hE x _)) (hDy _ _ (pt_mem hE y _))
        (pt_coset hE x (hdvd n m hnm)) (pt_coset hE y (hdvd n m hnm)))
  refine ⟨⟨_, hs⟩, fun n => ⟨Modulus.mul n D, fun m hm a b ha hb => ?_⟩, fun p hp => ?_⟩
  · exact coset_mul hE (hDx _ _ ha) (hDy _ _ (pt_mem hE y _))
      (adele_coset hE x _ (pt_mem hE x _) (adele_mono x hm ha))
      (adele_coset hE y _ (pt_mem hE y _) (adele_mono y hm hb))
  · refine adele_ext hE fun n => ?_
    obtain ⟨M, hM⟩ := hp n
    let m := Modulus.mul (Modulus.mul n D) M
    refine ⟨pt hE x m * pt hE y m, hM m (divides_mul_left _ _) _ _ (pt_mem hE x m) (pt_mem hE y m), ?_⟩
    exact coset_mul hE (hDx _ _ (pt_mem hE x m)) (hDy _ _ (pt_mem hE y _))
      (pt_coset hE x (divides_mul_right _ _)) (pt_coset hE y (divides_mul_right _ _))

/-! ## Conjugation -/

theorem conjAdele : TheoryLayer.FiniteAdeles.ConjAdele N := by
  intro E hE' x
  have hCM := hE'.isCMField
  have hconj : ∀ z, integers N E z → integers N E (conj z) :=
    TheoryLayer.Proofs.NumberFields.integersConj N E hCM
  refine ⟨fun n => ?_, fun n m hnm z hz => ?_⟩
  · obtain ⟨a, ha, hx⟩ := x.mem.1 n
    refine ⟨conj a, hCM.conj_mem a ha, ?_⟩
    show image conj (x.val n) = coset N E (conj a) n.val
    rw [hx, image_conj_coset hconj]
  · obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, adele_mono x hnm hw, rfl⟩

end

omit [TheoryLayer.Fields.Claims] [TheoryLayer.Arithmetic.Claims1] in
/-- The claims of the book `Fields`, for the statement below. -/
local instance assumeFields' : TheoryLayer.Fields.Claims := TheoryLayer.Proofs.Fields.claims

omit [TheoryLayer.Fields.Claims] [TheoryLayer.Arithmetic.Claims1] in
/-- The first claims of the book `Arithmetic`, for the statement below. -/
local instance assumeArithmetic1' : TheoryLayer.Arithmetic.Claims1 := TheoryLayer.Proofs.Arithmetic.claims1

omit [TheoryLayer.Fields.Claims] [TheoryLayer.Arithmetic.Claims1] in
/-- **The first claims of the book `TheoryLayer.Drafts.FiniteAdeles`** (with those of the book `NumberFields`). -/
theorem claims1 : TheoryLayer.FiniteAdeles.Claims1 :=
  { TheoryLayer.Proofs.NumberFields.claims with
    adeleOfIsAdele := fun N => @adeleOfIsAdele assumeFields' assumeArithmetic1' N
    adeleSumExistsUnique := fun N => @adeleSumExistsUnique assumeFields' assumeArithmetic1' N
    adeleNegExistsUnique := fun N => @adeleNegExistsUnique assumeFields' assumeArithmetic1' N
    adeleProductExistsUnique := fun N => @adeleProductExistsUnique assumeFields' assumeArithmetic1' N
    conjAdele := fun N => @conjAdele assumeFields' assumeArithmetic1' N }

end TheoryLayer.Proofs.FiniteAdeles
