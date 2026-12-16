import Mathlib
import TheoryLayer.Drafts.FiniteAdeles
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.NumberFields
import TheoryLayer.Proofs.FiniteAdeles.Basic
import TheoryLayer.Proofs.FiniteAdeles.Operations

/-!
# Finite adeles: the commutative ring, the diagonal embedding and conjugation

Untrusted proof code for the book `TheoryLayer.Drafts.FiniteAdeles`. Everything here holds under **any** proof `c` of
the first claims (a proposition): the operations are the book's (`the` of the first claims), and only their defining
properties are used (`add_spec`, `neg_spec`, `mul_spec`).

* `isCommRing`: **the second claim**. Each ring axiom `u = v` is proved with `adele_ext`, by exhibiting a common
  point of the residue classes `u n` and `v n`: e.g. for `(x y) z = x (y z)`, the moduli `M` of the products give a
  modulus `m'` such that `(a b) c = a (b c)` lies in both, for points `a ∈ x m'`, `b ∈ y m'`, `c ∈ z m'`.
* `adeleOf_add`, `adeleOf_mul`, `adeleOf_neg`, `adeleOf_injective`: the diagonal embedding is an injective ring
  homomorphism (`adeleOfRingHom`, a claim of the last step).
* `adeleConj_add`, `adeleConj_mul`, `adeleConj_adeleOf`, `adeleConj_adeleConj`: conjugation of adeles of a CM field is
  an involutive ring homomorphism extending complex conjugation on `E`.
-/

namespace TheoryLayer.Proofs.FiniteAdeles

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included image)
open TheoryLayer.Logic (the)
open TheoryLayer.Proofs.Logic (the_spec eq_the)
open TheoryLayer.UnitaryGroup (conj)
open TheoryLayer.Arithmetic (Divides)
open TheoryLayer.AlgebraicNumbers (toC)
open TheoryLayer.NumberFields (IsSubfield IsNumberField integers IsCMField NumberField CMField)
open TheoryLayer.FiniteAdeles (Modulus coset IsCoset IsFiniteAdele FiniteAdele IsAdeleSum IsAdeleNeg IsAdeleProduct
  adeleOf adeleConj)
open TheoryLayer.Rings (IsCommRing)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields

section Ring

variable [c : TheoryLayer.FiniteAdeles.Claims1] {N : NumberSystem} {E : Subset N.C} [hE : NumberField N E]

/-! ## The defining properties of the operations -/

theorem add_spec (x y : FiniteAdele N E) : IsAdeleSum N E x y (Arithmetic.add x y) :=
  the_spec (c.adeleSumExistsUnique N E x y)

theorem neg_spec (x : FiniteAdele N E) : IsAdeleNeg N E x (Arithmetic.neg x) :=
  the_spec (c.adeleNegExistsUnique N E x)

theorem mul_spec (x y : FiniteAdele N E) : IsAdeleProduct N E x y (Arithmetic.mul x y) :=
  the_spec (c.adeleProductExistsUnique N E x y)

theorem adeleOf_val (z : N.C) (hz : E z) (n : Modulus N) : (adeleOf N E z hz).val n = coset N E z n.val := rfl

theorem zero_val (n : Modulus N) : (Arithmetic.zero : FiniteAdele N E).val n = coset N E 0 n.val := rfl

theorem one_val (n : Modulus N) : (Arithmetic.one : FiniteAdele N E).val n = coset N E 1 n.val := rfl

omit c hE in
theorem divides_mul_mul_left (a b c : Modulus N) : Divides N a.val (Modulus.mul (Modulus.mul a b) c).val :=
  divides_trans (divides_mul_right a b) (divides_mul_right _ c)

omit c hE in
theorem divides_mul_mul_mid (a b c : Modulus N) : Divides N b.val (Modulus.mul (Modulus.mul a b) c).val :=
  divides_trans (divides_mul_left a b) (divides_mul_right _ c)

/-! ## The second claim: the finite adeles form a commutative ring -/

/-- **The finite adeles form a commutative ring**, for any proof of the first claims. -/
theorem isCommRing : IsCommRing (FiniteAdele N E) := by
  have hN := hE.isNumberField
  refine ⟨fun a b c => ?_, fun a b => ?_, fun a => ?_, fun a => ?_, fun a b c => ?_, fun a b => ?_, fun a => ?_,
    fun a b c => ?_⟩
  · -- add_assoc
    refine adele_ext hN fun n => ?_
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a n
    obtain ⟨q, -, hq⟩ := adele_nonempty hN b n
    obtain ⟨r, -, hr⟩ := adele_nonempty hN c n
    refine ⟨p + q + r, add_spec _ _ n _ _ (add_spec _ _ n _ _ hp hq) hr, ?_⟩
    rw [add_assoc]
    exact add_spec _ _ n _ _ hp (add_spec _ _ n _ _ hq hr)
  · -- add_comm
    refine adele_ext hN fun n => ?_
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a n
    obtain ⟨q, -, hq⟩ := adele_nonempty hN b n
    refine ⟨p + q, add_spec _ _ n _ _ hp hq, ?_⟩
    rw [add_comm]
    exact add_spec _ _ n _ _ hq hp
  · -- add_zero
    refine adele_ext hN fun n => ?_
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a n
    refine ⟨p + 0, add_spec _ _ n _ _ hp (mem_coset_self hN 0 n.val), ?_⟩
    rw [add_zero]
    exact hp
  · -- add_neg
    refine adele_ext hN fun n => ?_
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a n
    refine ⟨p + -p, add_spec _ _ n _ _ hp (neg_spec _ n _ hp), ?_⟩
    rw [add_neg_cancel]
    exact mem_coset_self hN 0 n.val
  · -- mul_assoc
    refine adele_ext hN fun n => ?_
    obtain ⟨M1, h1⟩ := mul_spec (Arithmetic.mul a b) c n
    obtain ⟨M2, h2⟩ := mul_spec a (Arithmetic.mul b c) n
    let m := Modulus.mul M1 M2
    obtain ⟨M3, h3⟩ := mul_spec a b m
    obtain ⟨M4, h4⟩ := mul_spec b c m
    let m' := Modulus.mul (Modulus.mul M3 M4) m
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a m'
    obtain ⟨q, -, hq⟩ := adele_nonempty hN b m'
    obtain ⟨r, -, hr⟩ := adele_nonempty hN c m'
    have hm : Divides N m.val m'.val := divides_mul_left _ _
    refine ⟨p * q * r, h1 m (divides_mul_right _ _) _ _ (h3 m' (divides_mul_mul_left _ _ _) _ _ hp hq)
      (adele_mono c hm hr), ?_⟩
    rw [mul_assoc]
    exact h2 m (divides_mul_left _ _) _ _ (adele_mono a hm hp) (h4 m' (divides_mul_mul_mid _ _ _) _ _ hq hr)
  · -- mul_comm
    refine adele_ext hN fun n => ?_
    obtain ⟨M1, h1⟩ := mul_spec a b n
    obtain ⟨M2, h2⟩ := mul_spec b a n
    let m := Modulus.mul M1 M2
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a m
    obtain ⟨q, -, hq⟩ := adele_nonempty hN b m
    refine ⟨p * q, h1 m (divides_mul_right _ _) _ _ hp hq, ?_⟩
    rw [mul_comm]
    exact h2 m (divides_mul_left _ _) _ _ hq hp
  · -- mul_one
    refine adele_ext hN fun n => ?_
    obtain ⟨M, h⟩ := mul_spec a Arithmetic.one n
    let m := Modulus.mul M n
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a m
    refine ⟨p * 1, h m (divides_mul_right _ _) _ _ hp (mem_coset_self hN 1 m.val), ?_⟩
    rw [mul_one]
    exact adele_mono a (divides_mul_left _ _) hp
  · -- mul_add
    refine adele_ext hN fun n => ?_
    obtain ⟨M1, h1⟩ := mul_spec a (Arithmetic.add b c) n
    obtain ⟨M2, h2⟩ := mul_spec a b n
    obtain ⟨M3, h3⟩ := mul_spec a c n
    let m := Modulus.mul (Modulus.mul M1 M2) M3
    obtain ⟨p, -, hp⟩ := adele_nonempty hN a m
    obtain ⟨q, -, hq⟩ := adele_nonempty hN b m
    obtain ⟨r, -, hr⟩ := adele_nonempty hN c m
    refine ⟨p * (q + r), h1 m (divides_mul_mul_left _ _ _) _ _ hp (add_spec _ _ m _ _ hq hr), ?_⟩
    rw [mul_add]
    exact add_spec _ _ n _ _ (h2 m (divides_mul_mul_mid _ _ _) _ _ hp hq) (h3 m (divides_mul_left _ _) _ _ hp hr)

/-! ## The diagonal embedding is an injective ring homomorphism -/

theorem adeleOf_add (z w : N.C) (hz : E z) (hw : E w) (hs : E (z + w)) :
    adeleOf N E (z + w) hs = Arithmetic.add (adeleOf N E z hz) (adeleOf N E w hw) :=
  eq_the _ _ fun _ _ _ ha hb => coset_add hE.isNumberField ha hb

theorem adeleOf_neg (z : N.C) (hz : E z) (hs : E (-z)) :
    adeleOf N E (-z) hs = Arithmetic.neg (adeleOf N E z hz) :=
  eq_the _ _ fun _ _ ha => coset_neg hE.isNumberField ha

theorem adeleOf_mul (z w : N.C) (hz : E z) (hw : E w) (hp : E (z * w)) :
    adeleOf N E (z * w) hp = Arithmetic.mul (adeleOf N E z hz) (adeleOf N E w hw) := by
  have hN := hE.isNumberField
  obtain ⟨D, hDz, hDw⟩ := exists_common_denominator N hN (adeleOf N E z hz) (adeleOf N E w hw)
  refine eq_the _ _ fun n => ⟨Modulus.mul n D, fun m hm a b ha hb => ?_⟩
  exact coset_mul hN (hDz m a ha) (hDw Modulus.one w (mem_coset_self hN w 1)) (coset_mono hN hm ha)
    (coset_mono hN hm hb)

theorem adeleOf_injective (z w : N.C) (hz : E z) (hw : E w) (h : adeleOf N E z hz = adeleOf N E w hw) : z = w := by
  have hN := hE.isNumberField
  refine eq_of_forall_coset hN hz hw fun n hn => ?_
  have h1 := congrArg (fun x : FiniteAdele N E => x.val ⟨n, hn⟩) h
  have h2 : coset N E w n w := mem_coset_self hN w n
  rw [show coset N E w n = coset N E z n from h1.symm] at h2
  exact h2

end Ring

/-- **The diagonal embedding is an injective ring homomorphism** (a claim of the last step). -/
theorem adeleOfRingHom [TheoryLayer.FiniteAdeles.Claims1] (N : NumberSystem) :
    TheoryLayer.FiniteAdeles.AdeleOfRingHom N := fun _ _ z w hz hw =>
  ⟨adeleOf_injective z w hz hw, fun hs => adeleOf_add z w hz hw hs, fun hp => adeleOf_mul z w hz hw hp⟩

/-- **The finite adeles form a commutative ring** (the second claim), for any proof of the first claims. -/
theorem adelesCommRing [TheoryLayer.FiniteAdeles.Claims1] (N : NumberSystem) :
    TheoryLayer.FiniteAdeles.AdelesCommRing N := fun _ _ => isCommRing

/-- **The second claim of the book `TheoryLayer.Drafts.FiniteAdeles`.** -/
theorem claims2 : TheoryLayer.FiniteAdeles.Claims2 :=
  { claims1 with adelesCommRing := fun N => @adelesCommRing claims1 N }

/-! ## Conjugation of adeles of a CM field -/

section Conj

variable [c : TheoryLayer.FiniteAdeles.Claims1] {N : NumberSystem} {E : Subset N.C} [hE : CMField N E]

theorem adeleConj_val (x : FiniteAdele N E) (n : Modulus N) : (adeleConj N E x).val n = image conj (x.val n) := rfl

/-- Conjugates of points of residue classes are points of the residue classes of the conjugate. -/
theorem conj_mem_adeleConj (x : FiniteAdele N E) {n : Modulus N} {a : N.C} (ha : x.val n a) :
    (adeleConj N E x).val n (conj a) := ⟨a, ha, rfl⟩

theorem adeleConj_adeleOf (z : N.C) (hz : E z) (hz' : E (conj z)) :
    adeleConj N E (adeleOf N E z hz) = adeleOf N E (conj z) hz' := by
  apply TheoryLayer.Proofs.Fields.Elem.ext'
  funext n
  exact image_conj_coset (TheoryLayer.Proofs.NumberFields.integersConj N E hE.isCMField) z n.val

theorem adeleConj_adeleConj (x : FiniteAdele N E) : adeleConj N E (adeleConj N E x) = x := by
  have hN := hE.isCMField.isNumberField
  refine adele_ext hN fun n => ?_
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x n
  refine ⟨p, ?_, hp⟩
  have := conj_mem_adeleConj (adeleConj N E x) (conj_mem_adeleConj x hp)
  rwa [TheoryLayer.Proofs.UnitaryGroup1.conj_conj] at this

theorem adeleConj_add (x y : FiniteAdele N E) :
    adeleConj N E (Arithmetic.add x y) = Arithmetic.add (adeleConj N E x) (adeleConj N E y) := by
  have hN := hE.isCMField.isNumberField
  refine adele_ext hN fun n => ?_
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x n
  obtain ⟨q, -, hq⟩ := adele_nonempty hN y n
  refine ⟨conj (p + q), conj_mem_adeleConj _ (add_spec _ _ n _ _ hp hq), ?_⟩
  rw [TheoryLayer.Proofs.UnitaryGroup1.conj_add]
  exact add_spec _ _ n _ _ (conj_mem_adeleConj x hp) (conj_mem_adeleConj y hq)

theorem adeleConj_mul (x y : FiniteAdele N E) :
    adeleConj N E (Arithmetic.mul x y) = Arithmetic.mul (adeleConj N E x) (adeleConj N E y) := by
  have hN := hE.isCMField.isNumberField
  refine adele_ext hN fun n => ?_
  obtain ⟨M1, h1⟩ := mul_spec x y n
  obtain ⟨M2, h2⟩ := mul_spec (adeleConj N E x) (adeleConj N E y) n
  let m := Modulus.mul M1 M2
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x m
  obtain ⟨q, -, hq⟩ := adele_nonempty hN y m
  refine ⟨conj (p * q), conj_mem_adeleConj _ (h1 m (divides_mul_right _ _) _ _ hp hq), ?_⟩
  rw [TheoryLayer.Proofs.UnitaryGroup1.conj_mul]
  exact h2 m (divides_mul_left _ _) _ _ (conj_mem_adeleConj x hp) (conj_mem_adeleConj y hq)

end Conj

end TheoryLayer.Proofs.FiniteAdeles
