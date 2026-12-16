import Mathlib
import TheoryLayer.Drafts.FiniteAdeles
import TheoryLayer.Proofs.NumberFields
import TheoryLayer.Proofs.FiniteAdeles.Basic
import TheoryLayer.Proofs.FiniteAdeles.Operations
import TheoryLayer.Proofs.FiniteAdeles.Ring
import TheoryLayer.Proofs.FiniteAdeles.Groups

/-!
# Finite adeles: the profinite completion of `O_E`, tensored with `ℚ`

Untrusted proof code. **Bridge** between the book's finite adeles (the inverse limit `lim_n E / n O_E` of residue
classes) and Mathlib, for a number field `E` with image `K = field hE : IntermediateField ℚ ℂ`:

* `ringOfIntegersEquiv`: the book's ring of integers `O_E` (as the subring `intSubring`) is Mathlib's `𝓞 K`, as rings;
* `profiniteCompletion K`: Mathlib's profinite completion of `𝓞 K`, the subring of compatible families in
  `Π_{n ≥ 1} 𝓞 K ⧸ (n)` (compatible along `Ideal.Quotient.factor`);
* `intAdeles`: the integral adeles `Ô_E`, a subring of the finite adeles; **`intAdelesEquiv : Ô_E ≃+*
  profiniteCompletion K`**: the integral adeles of the book are the profinite completion of `𝓞 K`;
* **`isLocalization`**: the finite adeles are the localization of `Ô_E` at the non-zero integers,
  `𝔸_{E,f} = Ô_E ⊗_ℤ ℚ` (every adele is `y / D` with `y` integral, `D ≥ 1`; `exists_intCast_mul_mem`).

Together: the book's `FiniteAdele N E` is `(lim_n 𝓞 K ⧸ (n)) ⊗_ℤ ℚ`, the usual finite adele ring of `K`. (The
identification with Mathlib's restricted product `DedekindDomain.FiniteAdeleRing (𝓞 K) K` is not made here.)
-/

noncomputable section

namespace TheoryLayer.Proofs.FiniteAdeles

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included image)
open TheoryLayer.Arithmetic (Divides)
open TheoryLayer.AlgebraicNumbers (toC)
open TheoryLayer.NumberFields (IsSubfield IsNumberField integers IsCMField NumberField CMField)
open TheoryLayer.FiniteAdeles (Modulus coset IsCoset IsFiniteAdele FiniteAdele IsIntegralAdele adeleOf)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.Rings
open TheoryLayer.Proofs.Representations (complexEquiv)
open TheoryLayer.Proofs.NumberFields (field complexEquiv_mem_field mem_integers_iff isIntegral_field_iff
  complexEquiv_apply_symm_apply complexEquiv_symm_apply_apply)
open scoped NumberField

attribute [local instance 100] TheoryLayer.Proofs.Fields.commRingOfField

/-! ## Moduli and positive natural numbers -/

section Moduli

variable {N : NumberSystem}

/-- The modulus `n` for a positive natural number `n`. -/
def modOf (n : ℕ+) : Modulus N := ⟨((n : ℕ) : N.Z), show (0 : N.Z) < ((n : ℕ) : N.Z) by exact_mod_cast n.pos⟩

/-- The positive natural number of a modulus. -/
noncomputable def pnatOf (n : Modulus N) : ℕ+ :=
  ⟨(intEquiv N.Z n.val).toNat, by
    have : 0 < intEquiv N.Z n.val := (TheoryLayer.Proofs.Arithmetic.intEquiv_pos_iff _).1 n.mem
    omega⟩

theorem modOf_pnatOf (n : Modulus N) : modOf (pnatOf n) = n := by
  apply TheoryLayer.Proofs.Fields.Elem.ext'
  show (((intEquiv N.Z n.val).toNat : ℕ) : N.Z) = n.val
  have : 0 < intEquiv N.Z n.val := (TheoryLayer.Proofs.Arithmetic.intEquiv_pos_iff _).1 n.mem
  apply TheoryLayer.Proofs.Arithmetic.intEquiv_injective
  rw [map_natCast]
  omega

theorem pnatOf_modOf (n : ℕ+) : pnatOf (modOf n : Modulus N) = n := by
  apply PNat.eq
  show (intEquiv N.Z ((n : ℕ) : N.Z)).toNat = n
  rw [map_natCast, Int.toNat_natCast]

theorem divides_modOf_iff (n m : ℕ+) : Divides N (modOf n : Modulus N).val (modOf m : Modulus N).val ↔ n ∣ m := by
  rw [TheoryLayer.Proofs.Arithmetic.divides_iff]
  show intEquiv N.Z ((n : ℕ) : N.Z) ∣ intEquiv N.Z ((m : ℕ) : N.Z) ↔ n ∣ m
  rw [map_natCast, map_natCast, Int.natCast_dvd_natCast, ← PNat.dvd_iff]

theorem divides_pnatOf (n m : Modulus N) (h : Divides N n.val m.val) : pnatOf n ∣ pnatOf m := by
  rw [← divides_modOf_iff (N := N), modOf_pnatOf, modOf_pnatOf]
  exact h

end Moduli

/-! ## The ring of integers -/

section Integers

variable [TheoryLayer.Fields.Claims] [TheoryLayer.Arithmetic.Claims1] {N : NumberSystem} {E : Subset N.C}
  (hE : IsNumberField N E)

/-- **Bridge: the book's ring of integers `O_E` is Mathlib's `𝓞 K`**, as rings. -/
noncomputable def ringOfIntegersEquiv : intSubring hE ≃+* 𝓞 (field hE.isSubfield) where
  toFun a := ⟨⟨complexEquiv N a.1, (complexEquiv_mem_field hE.isSubfield _).2 a.2.1⟩,
    (isIntegral_field_iff hE.isSubfield _).2 ((mem_integers_iff E a.1).1 a.2).2⟩
  invFun y := ⟨(complexEquiv N).symm ((y : field hE.isSubfield) : ℂ), (mem_integers_iff E _).2
    ⟨(y : field hE.isSubfield).2, by
      rw [complexEquiv_apply_symm_apply]; exact (isIntegral_field_iff hE.isSubfield _).1 y.2⟩⟩
  left_inv a := Subtype.ext (complexEquiv_symm_apply_apply _)
  right_inv y := NumberField.RingOfIntegers.ext (Subtype.ext (complexEquiv_apply_symm_apply _))
  map_mul' a b := NumberField.RingOfIntegers.ext (Subtype.ext (map_mul (complexEquiv N) a.1 b.1))
  map_add' a b := NumberField.RingOfIntegers.ext (Subtype.ext (map_add (complexEquiv N) a.1 b.1))

theorem ringOfIntegersEquiv_natCast (k : ℕ) :
    ringOfIntegersEquiv hE ⟨toC N (k : N.Z), integers_toC hE _⟩ = (k : 𝓞 (field hE.isSubfield)) := by
  rw [← map_natCast (ringOfIntegersEquiv hE) k]
  congr 1
  apply Subtype.ext
  exact TheoryLayer.Proofs.NumberFields.toC_natCast k

/-- **Congruences** modulo `n O_E` are congruences in `𝓞 K` modulo the ideal `(n)`. -/
theorem mk_eq_iff (a b : intSubring hE) (n : ℕ+) :
    Ideal.Quotient.mk (Ideal.span {((n : ℕ) : 𝓞 (field hE.isSubfield))}) (ringOfIntegersEquiv hE a) =
      Ideal.Quotient.mk _ (ringOfIntegersEquiv hE b) ↔ coset N E a.1 ((n : ℕ) : N.Z) b.1 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton', ← ringOfIntegersEquiv_natCast hE]
  constructor
  · rintro ⟨d, hd⟩
    let d' := (ringOfIntegersEquiv hE).symm d
    refine ⟨-d'.1, (-d').2, ?_⟩
    have h1 : d' * ⟨toC N ((n : ℕ) : N.Z), integers_toC hE _⟩ = a - b := by
      apply (ringOfIntegersEquiv hE).injective
      rw [map_mul, map_sub, RingEquiv.apply_symm_apply, hd]
    have h2 := congrArg Subtype.val h1
    show b.1 = a.1 + toC N ((n : ℕ) : N.Z) * -d'.1
    have h3 : d'.1 * toC N ((n : ℕ) : N.Z) = a.1 - b.1 := h2
    linear_combination h3
  · intro h
    obtain ⟨d, hd, hab⟩ := (mem_coset_iff a.1 b.1 _).1 h
    refine ⟨ringOfIntegersEquiv hE ⟨-d, integers_neg hE hd⟩, ?_⟩
    rw [← map_mul, ← map_sub]
    congr 1
    apply Subtype.ext
    show -d * toC N ((n : ℕ) : N.Z) = a.1 - b.1
    rw [hab]
    ring

end Integers

/-! ## The profinite completion of `𝓞 K` -/

section Profinite

variable (K : Type) [Field K] [_root_.NumberField K]

omit [_root_.NumberField K] in
theorem span_le_of_dvd {n m : ℕ+} (h : n ∣ m) :
    Ideal.span {((m : ℕ) : 𝓞 K)} ≤ Ideal.span {((n : ℕ) : 𝓞 K)} :=
  Ideal.span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast (PNat.dvd_iff.1 h))

/-- **The profinite completion of `𝓞 K`**: the compatible families in `Π_{n ≥ 1} 𝓞 K ⧸ (n)`, the inverse limit of
the rings `𝓞 K ⧸ (n)` along divisibility. -/
def profiniteCompletion : Subring (∀ n : ℕ+, 𝓞 K ⧸ Ideal.span {((n : ℕ) : 𝓞 K)}) where
  carrier := {f | ∀ (n m : ℕ+) (h : n ∣ m), Ideal.Quotient.factor (span_le_of_dvd K h) (f m) = f n}
  zero_mem' := fun n m h => map_zero _
  one_mem' := fun n m h => map_one _
  add_mem' := fun {f g} hf hg n m h => by
    show Ideal.Quotient.factor _ (f m + g m) = f n + g n
    rw [map_add, hf n m h, hg n m h]
  mul_mem' := fun {f g} hf hg n m h => by
    show Ideal.Quotient.factor _ (f m * g m) = f n * g n
    rw [map_mul, hf n m h, hg n m h]
  neg_mem' := fun {f} hf n m h => by
    show Ideal.Quotient.factor _ (-f m) = -f n
    rw [map_neg, hf n m h]

omit [_root_.NumberField K] in
theorem mem_profiniteCompletion (f : ∀ n : ℕ+, 𝓞 K ⧸ Ideal.span {((n : ℕ) : 𝓞 K)}) :
    f ∈ profiniteCompletion K ↔
      ∀ (n m : ℕ+) (h : n ∣ m), Ideal.Quotient.factor (span_le_of_dvd K h) (f m) = f n := Iff.rfl

end Profinite

/-! ## Integral adeles -/

section IntAdeles

/-- The image of a number field of the book is a number field of Mathlib. -/
instance numberField_field [TheoryLayer.Fields.Claims] [TheoryLayer.Arithmetic.Claims1] {N : NumberSystem}
    {E : Subset N.C} [hE : NumberField N E] : _root_.NumberField (field hE.isNumberField.isSubfield) := by
  have := TheoryLayer.Proofs.NumberFields.finiteDimensional N hE.isNumberField
  exact TheoryLayer.Proofs.NumberFields.numberField _

variable [c : TheoryLayer.FiniteAdeles.Claims2] {N : NumberSystem} {E : Subset N.C} [hE : NumberField N E]

theorem isIntegralAdele_neg {x : FiniteAdele N E} (hx : IsIntegralAdele N E x) : IsIntegralAdele N E (-x) :=
  fun n a ha => by
  have hN := hE.isNumberField
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x n
  have h1 : (-x).val n (-p) := neg_spec x n p hp
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff _ a n.val).1 (adele_coset hN (-x) n h1 ha)
  exact integers_add hN (integers_neg hN (hx n p hp)) (integers_mul hN (integers_toC hN _) hb)

variable (N E) in
/-- **The integral adeles** `Ô_E`, a subring of the finite adeles. -/
def intAdeles : Subring (FiniteAdele N E) where
  carrier := {x | IsIntegralAdele N E x}
  zero_mem' := isIntegralAdele_zero
  one_mem' := isIntegralAdele_one
  add_mem' := isIntegralAdele_add
  mul_mem' := isIntegralAdele_mul
  neg_mem' := isIntegralAdele_neg

/-- The point chosen in a residue class of an integral adele, as an element of `O_E`. -/
noncomputable def rep (x : intAdeles N E) (n : Modulus N) : intSubring hE.isNumberField :=
  ⟨pt hE.isNumberField x.1 n, x.2 n _ (pt_mem hE.isNumberField x.1 n)⟩

theorem rep_mem (x : intAdeles N E) (n : Modulus N) : x.1.val n (rep x n).1 := pt_mem hE.isNumberField x.1 n

/-- Points of residue classes of integral adeles, as elements of `O_E`. -/
theorem mk_eq_of_mem (x : intAdeles N E) (k : ℕ+) {a : intSubring hE.isNumberField}
    (ha : x.1.val (modOf k) a.1) :
    Ideal.Quotient.mk (Ideal.span {((k : ℕ) : 𝓞 (field hE.isNumberField.isSubfield))})
      (ringOfIntegersEquiv hE.isNumberField a) =
    Ideal.Quotient.mk _ (ringOfIntegersEquiv hE.isNumberField (rep x (modOf k))) :=
  (mk_eq_iff hE.isNumberField a _ k).2 (adele_coset hE.isNumberField x.1 (modOf k) ha (rep_mem x (modOf k)))

/-- **Reduction modulo `n`** of integral adeles, a ring homomorphism `Ô_E → 𝓞 K ⧸ (n)`. -/
noncomputable def reduce (k : ℕ+) :
    intAdeles N E →+* 𝓞 (field hE.isNumberField.isSubfield) ⧸
      Ideal.span {((k : ℕ) : 𝓞 (field hE.isNumberField.isSubfield))} where
  toFun x := Ideal.Quotient.mk _ (ringOfIntegersEquiv hE.isNumberField (rep x (modOf k)))
  map_one' := by
    have hN := hE.isNumberField
    have h := mk_eq_of_mem (1 : intAdeles N E) k (a := 1) (mem_coset_self hN 1 _)
    rw [← h, map_one, map_one]
  map_zero' := by
    have hN := hE.isNumberField
    have h := mk_eq_of_mem (0 : intAdeles N E) k (a := 0) (mem_coset_self hN 0 _)
    rw [← h, map_zero, map_zero]
  map_add' x y := by
    have hN := hE.isNumberField
    have h := mk_eq_of_mem (x + y) k (a := rep x (modOf k) + rep y (modOf k))
      (add_spec x.1 y.1 (modOf k) _ _ (rep_mem x _) (rep_mem y _))
    rw [← h, map_add, map_add]
  map_mul' x y := by
    have hN := hE.isNumberField
    obtain ⟨M, hM⟩ := mul_spec x.1 y.1 (modOf k)
    let m := Modulus.mul M (modOf k)
    have hkm : Divides N (modOf k : Modulus N).val m.val := divides_mul_left _ _
    have hpq : (x * y).1.val (modOf k) (rep x m * rep y m).1 :=
      hM m (divides_mul_right _ _) _ _ (rep_mem x m) (rep_mem y m)
    have h := mk_eq_of_mem (x * y) k hpq
    rw [← h, map_mul, map_mul]
    rw [mk_eq_of_mem x k (adele_mono x.1 hkm (rep_mem x m)), mk_eq_of_mem y k (adele_mono y.1 hkm (rep_mem y m))]

/-- The integral adeles as compatible families. -/
noncomputable def toProfinite : intAdeles N E →+* profiniteCompletion (field hE.isNumberField.isSubfield) :=
  RingHom.codRestrict (RingHom.pi fun k => reduce k) _ fun x =>
    (mem_profiniteCompletion _ _).2 fun n m h => by
    show Ideal.Quotient.factor _ (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.factor_mk]
    exact mk_eq_of_mem x n (adele_mono x.1 ((divides_modOf_iff n m).2 h) (rep_mem x (modOf m)))

theorem toProfinite_apply (x : intAdeles N E) (k : ℕ+) : (toProfinite x).1 k = reduce k x := rfl

theorem toProfinite_injective : Function.Injective (toProfinite : intAdeles N E → _) := by
  intro x y hxy
  have hN := hE.isNumberField
  have key : ∀ k : ℕ+, x.1.val (modOf k) (rep y (modOf k)).1 := fun k => by
    have h1 : reduce k x = reduce k y := congrFun (congrArg Subtype.val hxy) k
    have h2 := (mk_eq_iff hN _ _ _).1 h1
    rw [adele_eq_coset hN x.1 (modOf k) (rep_mem x (modOf k))]
    exact h2
  apply Subtype.ext
  refine adele_ext hN fun n => ⟨(rep y n).1, ?_, rep_mem y n⟩
  have := key (pnatOf n)
  rwa [modOf_pnatOf] at this

theorem toProfinite_surjective : Function.Surjective (toProfinite : intAdeles N E → _) := by
  intro f
  have hN := hE.isNumberField
  choose s hs using fun k => Ideal.Quotient.mk_surjective (f.1 k)
  let a : ℕ+ → intSubring hN := fun k => (ringOfIntegersEquiv hN).symm (s k)
  have hfa : ∀ k, Ideal.Quotient.mk _ (ringOfIntegersEquiv hN (a k)) = f.1 k := fun k => by
    rw [RingEquiv.apply_symm_apply, hs]
  let r : Modulus N → N.C := fun n => (a (pnatOf n)).1
  have hcompat : ∀ n m : Modulus N, Divides N n.val m.val → coset N E (r n) n.val (r m) := by
    intro n m h
    have h1 := f.2 (pnatOf n) (pnatOf m) (divides_pnatOf n m h)
    rw [← hfa, ← hfa, Ideal.Quotient.factor_mk] at h1
    have h2 := (mk_eq_iff hN _ _ _).1 h1.symm
    rwa [show (((pnatOf n : ℕ) : N.Z)) = n.val from congrArg Elem.val (modOf_pnatOf n)] at h2
  have hx := isFiniteAdele_of hN r (fun n => (a _).2.1) hcompat
  let x : FiniteAdele N E := ⟨_, hx⟩
  have hxI : x ∈ intAdeles N E := fun n z hz => by
    obtain ⟨b, hb, rfl⟩ := (mem_coset_iff _ z _).1 hz
    exact integers_add hN (a _).2 (integers_mul hN (integers_toC hN _) hb)
  refine ⟨⟨x, hxI⟩, Subtype.ext (funext fun k => ?_)⟩
  show reduce k ⟨x, hxI⟩ = f.1 k
  have h1 := mk_eq_of_mem ⟨x, hxI⟩ k (a := a (pnatOf (modOf k))) (mem_coset_self hN _ _)
  rw [pnatOf_modOf] at h1
  exact h1.symm.trans (hfa k)

/-- **Bridge: the integral adeles of the book are the profinite completion of `𝓞 K`.** -/
noncomputable def intAdelesEquiv :
    intAdeles N E ≃+* profiniteCompletion (field hE.isNumberField.isSubfield) :=
  RingEquiv.ofBijective toProfinite ⟨toProfinite_injective, toProfinite_surjective⟩

/-! ## The finite adeles are the localization of `Ô_E` at the non-zero integers -/

theorem adeleOf_toC (n : N.Z) (h : E (toC N n)) :
    adeleOf N E (toC N n) h = ((intEquiv N.Z n : ℤ) : FiniteAdele N E) := by
  have h1 : adeleOfHom ((intEquiv N.Z n : ℤ) : subring hE.isNumberField.isSubfield) =
      ((intEquiv N.Z n : ℤ) : FiniteAdele N E) := map_intCast _ _
  rw [← h1, adeleOfHom_apply]
  exact adeleOf_congr (by rw [toC_eq_intCast, SubringClass.coe_intCast]) _ _

/-- **Every finite adele is `y / D`** with `y` integral and `D ≥ 1` an integer: `D x` is integral. -/
theorem exists_intCast_mul_mem (x : FiniteAdele N E) :
    ∃ D : ℕ, 0 < D ∧ ((D : FiniteAdele N E) * x) ∈ intAdeles N E := by
  have hN := hE.isNumberField
  obtain ⟨D, hD⟩ := adele_exists_denominator hN x
  obtain ⟨k, hk⟩ := exists_natCast_of_nonneg D.val (Or.inl D.mem)
  have hk0 : (0 : N.Z) < (k : N.Z) := hk ▸ D.mem
  refine ⟨k, by exact_mod_cast hk0, fun n z hz => ?_⟩
  have hc : ((k : ℕ) : FiniteAdele N E) =
      adeleOf N E (toC N (k : N.Z)) (TheoryLayer.Proofs.NumberFields.toC_mem hN.isSubfield _) := by
    rw [adeleOf_toC, map_natCast, Int.cast_natCast]
  rw [hc] at hz
  obtain ⟨M, hM⟩ := mul_spec (adeleOf N E (toC N (k : N.Z)) (TheoryLayer.Proofs.NumberFields.toC_mem hN.isSubfield _))
    x n
  let m := Modulus.mul M n
  have h1 := hM m (divides_mul_right _ _) _ _ (mem_coset_self hN (toC N (k : N.Z)) m.val) (pt_mem hN x m)
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff _ z _).1 (adele_coset hN _ n h1 hz)
  refine integers_add hN ?_ (integers_mul hN (integers_toC hN _) hb)
  have := hD m _ (pt_mem hN x m)
  rw [hk] at this
  exact this

/-- Non-zero integers are units in the finite adeles. -/
theorem isUnit_intCast {k : ℤ} (hk : k ≠ 0) : IsUnit (k : FiniteAdele N E) := by
  have hN := hE.isNumberField
  have hS := hN.isSubfield
  let z : N.C := (complexEquiv N).symm (k : ℂ)
  let w : N.C := (complexEquiv N).symm ((k : ℂ)⁻¹)
  have hz : E z := (complexEquiv_mem_field hS z).1 (by
    rw [complexEquiv_apply_symm_apply]; exact intCast_mem _ k)
  have hw : E w := (complexEquiv_mem_field hS w).1 (by
    rw [complexEquiv_apply_symm_apply]; exact inv_mem (intCast_mem _ k))
  have hzw : z * w = 1 := by
    apply TheoryLayer.Proofs.AlgebraicNumbers.complexEquiv_injective
    rw [map_mul, complexEquiv_apply_symm_apply, complexEquiv_apply_symm_apply, map_one,
      mul_inv_cancel₀ (by exact_mod_cast hk)]
  have hzk : (⟨z, hz⟩ : subring hS) = (k : subring hS) := Subtype.ext (by
    apply TheoryLayer.Proofs.AlgebraicNumbers.complexEquiv_injective
    show complexEquiv N z = complexEquiv N ((k : subring hS) : N.C)
    rw [complexEquiv_apply_symm_apply, SubringClass.coe_intCast, map_intCast])
  refine IsUnit.of_mul_eq_one (adeleOfHom (⟨w, hw⟩ : subring hS)) ?_
  rw [← map_intCast (adeleOfHom (E := E)), ← hzk, ← map_mul]
  have : (⟨z, hz⟩ : subring hS) * ⟨w, hw⟩ = 1 := Subtype.ext hzw
  rw [this, map_one]

/-- The integral adeles are an algebra over `ℤ`, and the finite adeles an algebra over the integral adeles. -/
theorem intAdeles_algebraMap_injective :
    Function.Injective (algebraMap (intAdeles N E) (FiniteAdele N E)) := Subtype.val_injective

/-- **Bridge: the finite adeles are the localization of the integral adeles at the non-zero integers**,
`𝔸_{E,f} = Ô_E ⊗_ℤ ℚ`. -/
theorem isLocalization :
    IsLocalization (Algebra.algebraMapSubmonoid (intAdeles N E) (nonZeroDivisors ℤ)) (FiniteAdele N E) where
  map_units := by
    rintro ⟨_, k, hk, rfl⟩
    show IsUnit (((algebraMap ℤ (intAdeles N E) k : intAdeles N E) : FiniteAdele N E))
    rw [algebraMap_int_eq, eq_intCast, SubringClass.coe_intCast]
    exact isUnit_intCast (nonZeroDivisors.ne_zero hk)
  surj x := by
    obtain ⟨D, hD, hDx⟩ := exists_intCast_mul_mem x
    refine ⟨⟨⟨_, hDx⟩, ⟨algebraMap ℤ (intAdeles N E) D, D, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hD.ne'),
      rfl⟩⟩, ?_⟩
    show x * ((algebraMap ℤ (intAdeles N E) D : intAdeles N E) : FiniteAdele N E) = (D : FiniteAdele N E) * x
    rw [algebraMap_int_eq, eq_intCast, SubringClass.coe_intCast, Int.cast_natCast, mul_comm]
  exists_of_eq {y₁ y₂} h := ⟨1, by rw [intAdeles_algebraMap_injective h]⟩

end IntAdeles

end TheoryLayer.Proofs.FiniteAdeles
