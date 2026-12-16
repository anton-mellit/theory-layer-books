import Mathlib
import TheoryLayer.Books.NumberFields
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.AlgebraicNumbers
import TheoryLayer.Proofs.NumberFields.Complex

/-!
# Number fields of the book as Mathlib's number fields

Untrusted proof code. The book `NumberFields` assumes the claims of the books `Fields` and `Arithmetic`; they are
provided from their proofs (scoped instances). Everything is transported to Mathlib along the ring isomorphism
`complexEquiv N : N.C ≃+* ℂ`.

**Bridges** (the book's notions are Mathlib's). For a subfield `E` of the book's `ℂ` (`hE : IsSubfield N E`):

* `field hE : IntermediateField ℚ ℂ`, the image of `E`; `complexEquiv_mem_field`: `φ z ∈ field hE ↔ z ∈ E`, where
  `φ = complexEquiv N`; `elemEquiv hE : Elem E ≃ field hE`;
* `isNumberField_iff`: `IsNumberField N E ↔ FiniteDimensional ℚ (field hE)`; then `field hE` is a Mathlib
  `NumberField` (`numberField`);
* `isRationalBasis_iff`: a rational basis of the book is a `ℚ`-basis of `field hE` (`Basis I ℚ (field hE)`);
* `isDegree_iff`: `IsDegree N E n ↔ intEquiv N.Z n = finrank ℚ (field hE)`: **the degree is `Module.finrank`**;
* `isAlgebraicInteger_iff`: `IsAlgebraicInteger N z ↔ IsIntegral ℤ (φ z)`;
* `mem_integers_iff`: `z ∈ integers N E ↔ φ z ∈ field hE ∧ IsIntegral ℤ (φ z)`, and `integersEquiv`: the ring of
  integers `Elem (integers N E)` is Mathlib's `𝓞 (field hE)`;
* `isTotallyReal_iff`: `IsTotallyReal N F ↔ IsNumberField N F ∧ NumberField.IsTotallyReal (field hF)` (Mathlib's
  totally real fields: all infinite places real);
* `realPlaceEquiv`: the real places of the book `RealPlace N F` are Mathlib's ring homomorphisms `field hF →+* ℝ`,
  and (`realPlaceEquivInfinitePlace`) Mathlib's real infinite places `{w : InfinitePlace (field hF) // w.IsReal}`;
* `isSubfield_iff`: the book's subfields of `ℂ` are Mathlib's `IntermediateField ℚ ℂ`;
* `complexEquiv_sum_mul`, `complexEquiv_sum_interval`: the book's finite sums (over a finite set, over an interval
  `{0, …, n}`) are Mathlib's;
* fixed fields: `isSubfield_fixedField`, `mem_field_fixedField_iff`: `x ∈ field (E⁺) ↔ x ∈ field E ∧ star x = x`;
* `forall_automorphism_im_iff`: "every automorphism of `ℂ` maps `F` into `ℝ`" in the book's and Mathlib's terms.

The CM bridge (`isCMField_iff`, with Mathlib's `NumberField.IsCMField`) is in `TheoryLayer.Proofs.NumberFields`.
-/

noncomputable section

namespace TheoryLayer.Proofs.NumberFields

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem HasSize Interval)
open TheoryLayer.UnitaryGroup (conj)
open TheoryLayer.AlgebraicNumbers (toC IsNatPowers IsRational IsAutomorphism)
open TheoryLayer.NumberFields (IsSubfield IsNumberField IsRationalBasis IsDegree IsAlgebraicInteger integers
  IsTotallyReal IsCMField fixedField IsRealPlace RealPlace)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.Representations (complexEquiv)
open TheoryLayer.Proofs.AlgebraicNumbers (complexEquiv_toC complexEquiv_conj complexEquiv_sum complexEquiv_injective
  isRational_iff isAutomorphism_iff isNatPowers_natCast isNatPowers_pow)
open TheoryLayer.Proofs.Arithmetic (intEquiv_injective intEquiv_intEquiv_symm intEquiv_symm_intEquiv
  intEquiv_nonneg_iff intEquiv_pos_iff intEquiv_le_iff realEquiv_cast)
open TheoryLayer.Proofs.UnitaryGroup1 (conj_conj conj_zero conj_one conj_add)
open Module

/-- The claims of the book `Arithmetic` (intervals are finite) hold. -/
scoped instance assumeArithmetic1 : TheoryLayer.Arithmetic.Claims1 := TheoryLayer.Proofs.Arithmetic.claims1

section Bridges

variable {N : NumberSystem}

/-! ## Basic facts about `complexEquiv` -/

theorem complexEquiv_symm_apply_apply (z : N.C) : (complexEquiv N).symm (complexEquiv N z) = z :=
  (complexEquiv N).symm_apply_apply z

theorem complexEquiv_apply_symm_apply (x : ℂ) : complexEquiv N ((complexEquiv N).symm x) = x :=
  (complexEquiv N).apply_symm_apply x

/-- The real and imaginary parts of `complexEquiv N z` are those of `z`, transported by `realEquiv`. -/
theorem complexEquiv_re (z : N.C) : (complexEquiv N z).re = realEquiv N.R z.re := rfl
theorem complexEquiv_im (z : N.C) : (complexEquiv N z).im = realEquiv N.R z.im := rfl

/-- A real number of the book as a complex number. -/
theorem complexEquiv_ofReal (r : N.R) :
    complexEquiv N (TheoryLayer.Numbers.Complex.ofReal r) = (realEquiv N.R r : ℂ) := by
  apply Complex.ext
  · rfl
  · show realEquiv N.R (0 : N.R) = 0
    exact map_zero _

/-- The book's imaginary part vanishes iff Mathlib's does. -/
theorem im_eq_zero_iff (z : N.C) : z.im = 0 ↔ (complexEquiv N z).im = 0 := by
  rw [complexEquiv_im]
  constructor
  · intro h; rw [h]; exact map_zero _
  · intro h
    apply TheoryLayer.Proofs.ExpLog.realEquiv_injective N
    rw [h]; exact (map_zero _).symm

/-- `toC` is the ring homomorphism `ℤ → ℂ`. -/
theorem toC_eq (n : N.Z) : toC N n = (complexEquiv N).symm (intEquiv N.Z n : ℂ) := by
  rw [← complexEquiv_toC, complexEquiv_symm_apply_apply]

theorem toC_natCast (k : ℕ) : toC N (k : N.Z) = (k : N.C) := by
  apply complexEquiv_injective
  rw [complexEquiv_toC, map_natCast, map_natCast]
  rfl

/-- The book's finite sums of products of complex numbers, in Mathlib. -/
theorem complexEquiv_sum_mul {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] (c e : I → N.C) :
    complexEquiv N (TheoryLayer.Fields.sum fun i => Arithmetic.mul (c i) (e i)) =
      ∑ i, complexEquiv N (c i) * complexEquiv N (e i) := by
  rw [complexEquiv_sum]
  exact Finset.sum_congr rfl fun i _ => map_mul (complexEquiv N) (c i) (e i)

/-! ## Subfields -/

section Subfield

variable {E : Subset N.C}

/-- **The image of a subfield of the book in `ℂ`**, as a subfield of Mathlib. -/
noncomputable def subfield (hE : IsSubfield N E) : Subfield ℂ where
  carrier := {x | E ((complexEquiv N).symm x)}
  zero_mem' := by
    show E _
    rw [map_zero]; exact hE.zero_mem
  one_mem' := by
    show E _
    rw [map_one]; exact hE.one_mem
  add_mem' := fun {x y} hx hy => by
    show E _
    rw [map_add]; exact hE.add_mem _ _ hx hy
  neg_mem' := fun {x} hx => by
    show E _
    rw [map_neg]; exact hE.neg_mem _ hx
  mul_mem' := fun {x y} hx hy => by
    show E _
    rw [map_mul]; exact hE.mul_mem _ _ hx hy
  inv_mem' := fun x hx => by
    show E _
    by_cases h0 : x = 0
    · rw [h0, inv_zero, map_zero]; exact hE.zero_mem
    · refine hE.inv_mem _ _ hx ?_
      show (complexEquiv N).symm x * (complexEquiv N).symm x⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ h0, map_one]

/-- **The image of a subfield of the book in `ℂ`**, as an intermediate field `ℚ ⊆ K ⊆ ℂ`. -/
noncomputable def field (hE : IsSubfield N E) : IntermediateField ℚ ℂ :=
  (subfield hE).toIntermediateField fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q

theorem mem_field_iff (hE : IsSubfield N E) (x : ℂ) : x ∈ field hE ↔ E ((complexEquiv N).symm x) := Iff.rfl

/-- **Bridge: membership in a subfield of the book is membership in its image.** -/
theorem complexEquiv_mem_field (hE : IsSubfield N E) (z : N.C) : complexEquiv N z ∈ field hE ↔ E z := by
  rw [mem_field_iff, complexEquiv_symm_apply_apply]

/-- The elements of a subfield of the book are the elements of its image. -/
noncomputable def elemEquiv (hE : IsSubfield N E) : Elem E ≃ field hE where
  toFun a := ⟨complexEquiv N a.val, (complexEquiv_mem_field hE _).2 a.mem⟩
  invFun x := ⟨(complexEquiv N).symm x, x.2⟩
  left_inv _ := Elem.ext' (complexEquiv_symm_apply_apply _)
  right_inv _ := Subtype.ext (complexEquiv_apply_symm_apply _)

@[simp] theorem elemEquiv_apply (hE : IsSubfield N E) (a : Elem E) :
    (elemEquiv hE a : ℂ) = complexEquiv N a.val := rfl

@[simp] theorem elemEquiv_symm_apply (hE : IsSubfield N E) (x : field hE) :
    ((elemEquiv hE).symm x).val = (complexEquiv N).symm x := rfl

/-- Conversely, an intermediate field of `ℂ` gives a subfield of the book. -/
theorem isSubfield_of_field (K : IntermediateField ℚ ℂ) : IsSubfield N fun z => complexEquiv N z ∈ K where
  zero_mem := by show complexEquiv N 0 ∈ K; rw [map_zero]; exact K.zero_mem
  one_mem := by show complexEquiv N 1 ∈ K; rw [map_one]; exact K.one_mem
  add_mem z w hz hw := by
    show complexEquiv N (z + w) ∈ K; rw [map_add]; exact K.add_mem hz hw
  neg_mem z hz := by show complexEquiv N (-z) ∈ K; rw [map_neg]; exact K.neg_mem hz
  mul_mem z w hz hw := by
    show complexEquiv N (z * w) ∈ K; rw [map_mul]; exact K.mul_mem hz hw
  inv_mem z w hz hzw := by
    have h1 : complexEquiv N z * complexEquiv N w = 1 := by
      rw [← map_mul]; exact (congrArg (complexEquiv N) hzw).trans (map_one _)
    show complexEquiv N w ∈ K
    rw [eq_inv_of_mul_eq_one_right h1]
    exact K.inv_mem hz

/-- **Bridge: the book's subfields of `ℂ` are Mathlib's.** -/
theorem isSubfield_iff : IsSubfield N E ↔ ∃ K : IntermediateField ℚ ℂ, ∀ z, E z ↔ complexEquiv N z ∈ K := by
  constructor
  · intro hE
    exact ⟨field hE, fun z => (complexEquiv_mem_field hE z).symm⟩
  · rintro ⟨K, hK⟩
    have h : E = fun z => complexEquiv N z ∈ K := funext fun z => propext (hK z)
    rw [h]
    exact isSubfield_of_field K

/-- Integers lie in every subfield of the book. -/
theorem toC_mem (hE : IsSubfield N E) (n : N.Z) : E (toC N n) := by
  rw [← complexEquiv_mem_field hE, complexEquiv_toC]
  exact intCast_mem _ _

/-! ## Finite dimension and bases -/

variable (hE : IsSubfield N E)

/-- A family of elements of `E`, as a family of elements of `field hE`. -/
noncomputable def familyIn {I : Type} (e : I → N.C) (he : ∀ i, E (e i)) : I → field hE :=
  fun i => ⟨complexEquiv N (e i), (complexEquiv_mem_field hE _).2 (he i)⟩

/-- Rational coefficients of the book, from rational numbers of Mathlib. -/
noncomputable def ratFamily {I : Type} (q : I → ℚ) : I → N.C := fun i => (complexEquiv N).symm (q i)

theorem isRational_ratFamily {I : Type} (q : I → ℚ) (i : I) : IsRational N (ratFamily q i) :=
  (isRational_iff _).2 ⟨q i, complexEquiv_apply_symm_apply _⟩

/-- Rational coefficients of the book are rational numbers of Mathlib. -/
theorem exists_ratFamily {I : Type} {c : I → N.C} (hc : ∀ i, IsRational N (c i)) : ∃ q : I → ℚ, c = ratFamily q := by
  choose q hq using fun i => (isRational_iff (c i)).1 (hc i)
  refine ⟨q, funext fun i => ?_⟩
  apply complexEquiv_injective
  rw [hq i]
  exact (complexEquiv_apply_symm_apply _).symm

/-- **The book's linear combinations** with rational coefficients are Mathlib's. -/
theorem eq_sum_iff {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] (e : I → N.C) (he : ∀ i, E (e i))
    (q : I → ℚ) (z : N.C) (hz : E z) :
    z = (TheoryLayer.Fields.sum fun i => Arithmetic.mul (ratFamily q i) (e i)) ↔
      (⟨complexEquiv N z, (complexEquiv_mem_field hE z).2 hz⟩ : field hE) = ∑ i, q i • familyIn hE e he i := by
  rw [← (complexEquiv N).injective.eq_iff, complexEquiv_sum_mul, Subtype.ext_iff, IntermediateField.coe_sum]
  refine Eq.congr_right (Finset.sum_congr rfl fun i _ => ?_)
  show complexEquiv N ((complexEquiv N).symm (q i)) * complexEquiv N (e i) = q i • complexEquiv N (e i)
  rw [complexEquiv_apply_symm_apply, Rat.smul_def]

/-- **Bridge: the book's number fields are the finite-dimensional subfields of `ℂ`.** -/
theorem isNumberField_iff : IsNumberField N E ↔ FiniteDimensional ℚ (field hE) := by
  constructor
  · rintro ⟨-, I, hI, e, he, hspan⟩
    have := finite_of_finite I
    let _ := Fintype.ofFinite I
    refine Module.Finite.of_surjective (Fintype.linearCombination ℚ (familyIn hE e he)) fun x => ?_
    obtain ⟨c, hc, hz⟩ := hspan _ ((mem_field_iff hE x).1 x.2)
    obtain ⟨q, rfl⟩ := exists_ratFamily hc
    refine ⟨q, ?_⟩
    rw [Fintype.linearCombination_apply]
    have := (eq_sum_iff hE e he q _ ((mem_field_iff hE x).1 x.2)).1 hz
    rw [← this]
    exact Subtype.ext (complexEquiv_apply_symm_apply _)
  · intro hfin
    let b := Module.finBasis ℚ (field hE)
    let e : Fin (finrank ℚ (field hE)) → N.C := fun i => (complexEquiv N).symm (b i)
    have he : ∀ i, E (e i) := fun i => (b i).2
    have hfam : familyIn hE e he = b := funext fun i => Subtype.ext (complexEquiv_apply_symm_apply _)
    have : TheoryLayer.Sets.Finite (Fin (finrank ℚ (field hE))) := finite_of_mathlib _
    refine ⟨hE, _, this, e, he, fun z hz => ⟨ratFamily (b.repr ⟨_, (complexEquiv_mem_field hE z).2 hz⟩),
      isRational_ratFamily _, ?_⟩⟩
    rw [eq_sum_iff hE e he _ z hz, hfam]
    exact (b.sum_repr _).symm

/-- **Bridge: the book's rational bases are Mathlib's `ℚ`-bases** of `field hE`. -/
theorem isRationalBasis_iff {I : Type} [TheoryLayer.Sets.Finite I] (e : I → N.C) :
    IsRationalBasis N E e ↔ ∃ he : ∀ i, E (e i), LinearIndependent ℚ (familyIn hE e he) ∧
      ∀ x : field hE, x ∈ Submodule.span ℚ (Set.range (familyIn hE e he)) := by
  have := finite_of_finite I
  let _ := Fintype.ofFinite I
  constructor
  · rintro ⟨he, hbasis⟩
    refine ⟨he, ?_, fun x => ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      obtain ⟨c, -, hc⟩ := hbasis 0 hE.zero_mem
      have h0 : (0 : N.C) = TheoryLayer.Fields.sum fun i => Arithmetic.mul (ratFamily (0 : I → ℚ) i) (e i) := by
        rw [eq_sum_iff hE e he 0 0 hE.zero_mem]
        apply Subtype.ext
        simp [map_zero]
      have hg' : (0 : N.C) = TheoryLayer.Fields.sum fun i => Arithmetic.mul (ratFamily g i) (e i) := by
        rw [eq_sum_iff hE e he g 0 hE.zero_mem, hg]
        exact Subtype.ext (map_zero _)
      have h1 := hc _ ⟨isRational_ratFamily g, hg'⟩
      have h2 := hc _ ⟨isRational_ratFamily 0, h0⟩
      have h3 := congrFun (h1.trans h2.symm) i
      have h4 := congrArg (complexEquiv N) h3
      simp only [ratFamily, complexEquiv_apply_symm_apply, Pi.zero_apply, Rat.cast_zero, Rat.cast_eq_zero] at h4
      exact h4
    · obtain ⟨c, hc, -⟩ := hbasis _ ((mem_field_iff hE x).1 x.2)
      obtain ⟨q, rfl⟩ := exists_ratFamily hc.1
      have := (eq_sum_iff hE e he q _ ((mem_field_iff hE x).1 x.2)).1 hc.2
      have hx : x = ∑ i, q i • familyIn hE e he i := by
        rw [← this]; exact Subtype.ext (complexEquiv_apply_symm_apply _).symm
      rw [hx]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨he, hli, hsp⟩
    let b : Basis I ℚ (field hE) := Basis.mk hli (fun x _ => hsp x)
    refine ⟨he, fun z hz => ?_⟩
    let x : field hE := ⟨complexEquiv N z, (complexEquiv_mem_field hE z).2 hz⟩
    refine ⟨ratFamily (b.repr x), ⟨isRational_ratFamily _, ?_⟩, ?_⟩
    · rw [eq_sum_iff hE e he _ z hz]
      have := b.sum_repr x
      simp only [b, Basis.mk_apply] at this
      exact this.symm
    · rintro c ⟨hc, hz'⟩
      obtain ⟨q, rfl⟩ := exists_ratFamily hc
      rw [eq_sum_iff hE e he _ z hz] at hz'
      have hq : q = b.repr x := by
        have h1 : x = ∑ i, q i • b i := by simpa [b, Basis.mk_apply] using hz'
        rw [h1, b.repr_sum_self]
      rw [hq]

/-- The number of elements of a rational basis is the dimension. -/
theorem isRationalBasis_card {I : Type} [TheoryLayer.Sets.Finite I] {e : I → N.C} (h : IsRationalBasis N E e) :
    Nat.card I = finrank ℚ (field hE) := by
  have := finite_of_finite I
  let _ := Fintype.ofFinite I
  obtain ⟨he, hli, hsp⟩ := (isRationalBasis_iff hE e).1 h
  rw [Module.finrank_eq_card_basis (Basis.mk hli (fun x _ => hsp x)), Nat.card_eq_fintype_card]

/-- **Bridge: the book's degree is Mathlib's `Module.finrank`.** -/
theorem isDegree_iff (hN : IsNumberField N E) (n : N.Z) :
    IsDegree N E n ↔ n = (finrank ℚ (field hE) : N.Z) := by
  constructor
  · rintro ⟨I, hI, e, he, hsize⟩
    rw [← isRationalBasis_card hE he]
    exact ((TheoryLayer.Proofs.Sets.hasSize_iff_card N I n).1 hsize).2
  · rintro rfl
    have hfin := (isNumberField_iff hE).1 hN
    let b := Module.finBasis ℚ (field hE)
    let e : Fin (finrank ℚ (field hE)) → N.C := fun i => (complexEquiv N).symm (b i)
    have he : ∀ i, E (e i) := fun i => (b i).2
    have hfam : familyIn hE e he = b := funext fun i => Subtype.ext (complexEquiv_apply_symm_apply _)
    have : TheoryLayer.Sets.Finite (Fin (finrank ℚ (field hE))) := finite_of_mathlib _
    refine ⟨_, this, e, (isRationalBasis_iff hE e).2 ⟨he, ?_, fun x => ?_⟩, ?_⟩
    · rw [hfam]; exact b.linearIndependent
    · rw [hfam, b.span_eq]; exact Submodule.mem_top
    · rw [TheoryLayer.Proofs.Sets.hasSize_iff_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact ⟨inferInstance, rfl⟩

/-! ## Fixed fields -/

include hE in
/-- The fixed field of complex conjugation in a subfield is a subfield. -/
theorem isSubfield_fixedField : IsSubfield N (fixedField N E) := by
  have hc : ∀ z w : N.C, conj z = conj w ↔ z = w := fun z w =>
    ⟨fun h => by rw [← conj_conj z, h, conj_conj], fun h => h ▸ rfl⟩
  have hfix : ∀ z, conj z = z ↔ star (complexEquiv N z) = complexEquiv N z := fun z => by
    rw [← complexEquiv_conj, (complexEquiv N).injective.eq_iff]
  refine ⟨⟨hE.zero_mem, conj_zero⟩, ⟨hE.one_mem, conj_one⟩, fun z w hz hw => ⟨hE.add_mem _ _ hz.1 hw.1, ?_⟩,
    fun z hz => ⟨hE.neg_mem _ hz.1, ?_⟩, fun z w hz hw => ⟨hE.mul_mem _ _ hz.1 hw.1, ?_⟩,
    fun z w hz hzw => ⟨hE.inv_mem _ _ hz.1 hzw, ?_⟩⟩
  · show conj (z + w) = z + w
    rw [conj_add, hz.2, hw.2]
  · show conj (-z) = -z
    rw [hfix, map_neg, star_neg, (hfix z).1 hz.2]
  · show conj (z * w) = z * w
    rw [TheoryLayer.Proofs.UnitaryGroup1.conj_mul, hz.2, hw.2]
  · rw [hfix]
    have h1 : complexEquiv N z * complexEquiv N w = 1 := by
      rw [← map_mul]; exact (congrArg (complexEquiv N) hzw).trans (map_one _)
    rw [eq_inv_of_mul_eq_one_right h1, star_inv₀, (hfix z).1 hz.2]

/-- **Bridge: the fixed field** `E⁺` is the fixed field of complex conjugation in `field hE`. -/
theorem mem_field_fixedField_iff (hfix : IsSubfield N (fixedField N E)) (x : ℂ) :
    x ∈ field hfix ↔ x ∈ field hE ∧ star x = x := by
  rw [mem_field_iff, mem_field_iff]
  show E _ ∧ conj _ = _ ↔ _
  rw [← (complexEquiv N).injective.eq_iff, complexEquiv_conj, complexEquiv_apply_symm_apply]

/-! ## Algebraic integers -/

/-- The interval `{0, …, n}` of the book with `n + 1 = D` is `Fin D`. -/
noncomputable def intervalFin {n : N.Z} {D : ℕ} (hD : n + 1 = D) :
    Elem (Interval N Arithmetic.zero n) ≃ Fin D where
  toFun k := ⟨(intEquiv N.Z k.val).toNat, by
    have h0 : 0 ≤ intEquiv N.Z k.val := (intEquiv_nonneg_iff _).1 k.mem.1
    have h1 : intEquiv N.Z k.val ≤ intEquiv N.Z n := (intEquiv_le_iff _ _).1 k.mem.2
    have h2 : intEquiv N.Z n + 1 = D := by
      have := congrArg (intEquiv N.Z) hD
      rwa [map_add, map_one, map_natCast] at this
    omega⟩
  invFun i := ⟨((i : ℕ) : N.Z), by
    refine ⟨(Nat.cast_nonneg (α := N.Z) (i : ℕ)), ?_⟩
    show ((i : ℕ) : N.Z) ≤ n
    have : ((i : ℕ) : N.Z) + 1 ≤ (D : N.Z) := by exact_mod_cast i.isLt
    rw [← hD] at this
    linarith⟩
  left_inv k := by
    apply Elem.ext'
    show (((intEquiv N.Z k.val).toNat : ℕ) : N.Z) = k.val
    apply intEquiv_injective
    rw [map_natCast, Int.toNat_of_nonneg ((intEquiv_nonneg_iff _).1 k.mem.1)]
  right_inv i := by
    apply Fin.ext
    show (intEquiv N.Z ((i : ℕ) : N.Z)).toNat = i
    rw [map_natCast, Int.toNat_natCast]

/-- **The book's sums over an interval `{0, …, n}`** are Mathlib's sums over `Fin D`, `D = n + 1`. -/
theorem complexEquiv_sum_interval {n : N.Z} {D : ℕ} (hD : n + 1 = D) (f : N.Z → N.C) :
    complexEquiv N (TheoryLayer.Fields.sum fun k : Elem (Interval N Arithmetic.zero n) => f k.val) =
      ∑ i : Fin D, complexEquiv N (f ((i : ℕ) : N.Z)) := by
  let _ : Fintype (Elem (Interval N Arithmetic.zero n)) := Fintype.ofEquiv (Fin D) (intervalFin hD).symm
  rw [complexEquiv_sum]
  refine Fintype.sum_equiv (intervalFin hD) _ _ fun k => ?_
  have hk : k.val = (((intervalFin hD k : Fin D) : ℕ) : N.Z) :=
    congrArg Elem.val ((intervalFin hD).symm_apply_apply k).symm
  rw [hk]

end Subfield

/-- **Bridge: the book's algebraic integers are Mathlib's** (integral over `ℤ`). -/
theorem isAlgebraicInteger_iff (z : N.C) : IsAlgebraicInteger N z ↔ IsIntegral ℤ (complexEquiv N z) := by
  classical
  constructor
  · rintro ⟨d, c, q, hq, hd, hsum⟩
    obtain ⟨D, rfl⟩ := exists_natCast_of_nonneg d (Or.inl hd)
    have hD : Arithmetic.add (D : N.Z) (Arithmetic.neg Arithmetic.one) + 1 = (D : N.Z) := by
      show (D : N.Z) - 1 + 1 = D
      ring
    have h2 := complexEquiv_sum_interval hD (fun m => Arithmetic.mul (toC N (c m)) (q m))
    have h1 : complexEquiv N z ^ D =
        ∑ i : Fin D, (intEquiv N.Z (c ((i : ℕ) : N.Z)) : ℂ) * complexEquiv N z ^ (i : ℕ) := by
      have h3 := (congrArg (complexEquiv N) hsum).trans h2
      rw [isNatPowers_natCast hq, map_pow] at h3
      rw [h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      show complexEquiv N (toC N (c _) * q _) = _
      rw [map_mul, complexEquiv_toC, isNatPowers_natCast hq, map_pow]
    let P : Polynomial ℤ := Polynomial.X ^ D -
      ∑ i : Fin D, Polynomial.C (intEquiv N.Z (c ((i : ℕ) : N.Z))) * Polynomial.X ^ (i : ℕ)
    refine ⟨P, Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt _), ?_⟩
    rw [← Polynomial.aeval_def]
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_sum, map_mul, eq_intCast, map_intCast]
    rw [h1, sub_self]
  · rintro ⟨P, hm, hP⟩
    set x := complexEquiv N z with hx
    set D := P.natDegree with hDdef
    have hD0 : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero hm h] at hP
        simp at hP
      · exact h
    have hsum : x ^ D + ∑ i : Fin D, (P.coeff i : ℂ) * x ^ (i : ℕ) = 0 := by
      have h := hP
      rw [hm.as_sum] at h
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C] at h
      simp only [algebraMap_int_eq, eq_intCast] at h
      rw [← hDdef, Finset.sum_range (fun i => (P.coeff i : ℂ) * x ^ i)] at h
      exact h
    have hD' : Arithmetic.add (D : N.Z) (Arithmetic.neg Arithmetic.one) + 1 = (D : N.Z) := by
      show (D : N.Z) - 1 + 1 = D
      ring
    refine ⟨(D : N.Z), fun k => (intEquiv N.Z).symm (-(P.coeff (intEquiv N.Z k).toNat)),
      fun m => z ^ (intEquiv N.Z m).toNat, isNatPowers_pow z, ?_, ?_⟩
    · show (0 : N.Z) < D
      exact_mod_cast hD0
    · apply complexEquiv_injective
      refine Eq.trans ?_ (complexEquiv_sum_interval hD' (fun m => Arithmetic.mul
        (toC N ((intEquiv N.Z).symm (-(P.coeff (intEquiv N.Z m).toNat)))) (z ^ (intEquiv N.Z m).toNat))).symm
      show complexEquiv N (z ^ (intEquiv N.Z (D : N.Z)).toNat) = _
      rw [map_natCast, Int.toNat_natCast, map_pow, ← hx]
      have : ∀ i : Fin D, complexEquiv N (Arithmetic.mul
          (toC N ((intEquiv N.Z).symm (-(P.coeff (intEquiv N.Z ((i : ℕ) : N.Z)).toNat))))
          (z ^ (intEquiv N.Z ((i : ℕ) : N.Z)).toNat)) = -((P.coeff i : ℂ) * x ^ (i : ℕ)) := fun i => by
        show complexEquiv N (toC N _ * z ^ _) = _
        rw [map_mul, complexEquiv_toC, intEquiv_intEquiv_symm, map_pow, map_natCast, Int.toNat_natCast, ← hx]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_neg_distrib]
      linear_combination hsum

/-- **Bridge: the book's ring of integers** `O_E` is the set of algebraic integers of `E`. -/
theorem mem_integers_iff (E : Subset N.C) (z : N.C) :
    integers N E z ↔ E z ∧ IsIntegral ℤ (complexEquiv N z) := by
  show E z ∧ IsAlgebraicInteger N z ↔ _
  rw [isAlgebraicInteger_iff]

/-- An element of `field hE` is an algebraic integer iff it is one as an element of `ℂ`. -/
theorem isIntegral_field_iff {E : Subset N.C} (hE : IsSubfield N E) (x : field hE) :
    IsIntegral ℤ x ↔ IsIntegral ℤ (x : ℂ) :=
  (isIntegral_algHom_iff (((field hE).val : field hE →+* ℂ).toIntAlgHom) Subtype.val_injective).symm

/-- **Bridge: the book's ring of integers is Mathlib's** `𝓞 (field hE)`. -/
noncomputable def integersEquiv {E : Subset N.C} (hE : IsSubfield N E) :
    Elem (integers N E) ≃ NumberField.RingOfIntegers (field hE) where
  toFun a := ⟨(elemEquiv hE) ⟨a.val, a.mem.1⟩,
    (isIntegral_field_iff hE _).2 ((mem_integers_iff E a.val).1 a.mem).2⟩
  invFun y := ⟨(complexEquiv N).symm ((y : field hE) : ℂ), (mem_integers_iff E _).2
    ⟨((y : field hE)).2, by rw [complexEquiv_apply_symm_apply]; exact (isIntegral_field_iff hE _).1 y.2⟩⟩
  left_inv a := Elem.ext' (complexEquiv_symm_apply_apply _)
  right_inv y := NumberField.RingOfIntegers.ext (Subtype.ext (complexEquiv_apply_symm_apply _))

/-! ## Automorphisms, totally real fields and real places -/

section Places

variable {F : Subset N.C} (hF : IsSubfield N F)

/-- **Bridge: "every automorphism of `ℂ` maps `F` into `ℝ`"**, in the book's and in Mathlib's terms. -/
theorem forall_automorphism_im_iff :
    (∀ σ, IsAutomorphism N σ → ∀ z, F z → (σ z).im = 0) ↔ ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ field hF, (τ x).im = 0 := by
  constructor
  · intro h τ x hx
    let σ : N.C → N.C := fun z => (complexEquiv N).symm (τ (complexEquiv N z))
    have hσ : IsAutomorphism N σ := (isAutomorphism_iff σ).2 ⟨τ, fun z => complexEquiv_apply_symm_apply _⟩
    have h1 := (im_eq_zero_iff _).1 (h σ hσ _ ((mem_field_iff hF x).1 hx))
    simpa only [σ, complexEquiv_apply_symm_apply] using h1
  · intro h σ hσ z hz
    obtain ⟨τ, hτ⟩ := (isAutomorphism_iff σ).1 hσ
    rw [im_eq_zero_iff, hτ]
    exact h τ _ ((complexEquiv_mem_field hF z).2 hz)

/-- **Bridge: the book's totally real fields are Mathlib's** (`NumberField.IsTotallyReal`: all infinite places are
real). -/
theorem isTotallyReal_iff :
    IsTotallyReal N F ↔ IsNumberField N F ∧ NumberField.IsTotallyReal (field hF) := by
  constructor
  · rintro ⟨hN, hσ⟩
    have := (isNumberField_iff hF).1 hN
    exact ⟨hN, (isTotallyReal_iff_forall_ringEquiv _).2 ((forall_automorphism_im_iff hF).1 hσ)⟩
  · rintro ⟨hN, hR⟩
    have := (isNumberField_iff hF).1 hN
    exact ⟨hN, (forall_automorphism_im_iff hF).2 ((isTotallyReal_iff_forall_ringEquiv _).1 hR)⟩

/-- A real place of the book as a ring homomorphism `field hF →+* ℝ`. -/
noncomputable def realPlaceToRingHom (τ : Elem F → N.R) (hτ : IsRealPlace N F τ) : field hF →+* ℝ where
  toFun x := realEquiv N.R (τ ((elemEquiv hF).symm x))
  map_one' := by
    show realEquiv N.R (τ ((elemEquiv hF).symm 1)) = 1
    rw [hτ.1 _ (by show (complexEquiv N).symm ((1 : field hF) : ℂ) = 1; exact map_one _)]
    exact map_one _
  map_mul' x y := by
    show realEquiv N.R (τ _) = realEquiv N.R (τ _) * realEquiv N.R (τ _)
    rw [hτ.2.2 ((elemEquiv hF).symm x) ((elemEquiv hF).symm y) ((elemEquiv hF).symm (x * y))
      (by show (complexEquiv N).symm ((x * y : field hF) : ℂ) = (complexEquiv N).symm x * (complexEquiv N).symm y
          rw [IntermediateField.coe_mul, map_mul])]
    exact map_mul (realEquiv N.R) _ _
  map_zero' := by
    show realEquiv N.R (τ ((elemEquiv hF).symm 0)) = 0
    have h := hτ.2.1 ((elemEquiv hF).symm 0) ((elemEquiv hF).symm 0) ((elemEquiv hF).symm 0)
      (by show (complexEquiv N).symm ((0 : field hF) : ℂ) = (complexEquiv N).symm ((0 : field hF) : ℂ) +
            (complexEquiv N).symm ((0 : field hF) : ℂ)
          rw [IntermediateField.coe_zero, map_zero, add_zero])
    have h' : τ ((elemEquiv hF).symm 0) = 0 := by
      have h'' : τ ((elemEquiv hF).symm 0) = τ ((elemEquiv hF).symm 0) + τ ((elemEquiv hF).symm 0) := h
      linarith
    rw [h', map_zero]
  map_add' x y := by
    show realEquiv N.R (τ _) = realEquiv N.R (τ _) + realEquiv N.R (τ _)
    rw [hτ.2.1 ((elemEquiv hF).symm x) ((elemEquiv hF).symm y) ((elemEquiv hF).symm (x + y))
      (by show (complexEquiv N).symm ((x + y : field hF) : ℂ) = (complexEquiv N).symm x + (complexEquiv N).symm y
          rw [IntermediateField.coe_add, map_add])]
    exact map_add (realEquiv N.R) _ _

/-- A ring homomorphism `field hF →+* ℝ` is a real place of the book. -/
theorem isRealPlace_of_ringHom (ψ : field hF →+* ℝ) :
    IsRealPlace N F fun a => (realEquiv N.R).symm (ψ (elemEquiv hF a)) := by
  refine ⟨fun a ha => ?_, fun a b s hs => ?_, fun a b p hp => ?_⟩
  · have : elemEquiv hF a = 1 := Subtype.ext (by
      show complexEquiv N a.val = 1
      rw [show a.val = 1 from ha]; exact map_one _)
    show (realEquiv N.R).symm (ψ (elemEquiv hF a)) = 1
    rw [this, map_one, map_one]
  · have : elemEquiv hF s = elemEquiv hF a + elemEquiv hF b := Subtype.ext (by
      show complexEquiv N s.val = complexEquiv N a.val + complexEquiv N b.val
      rw [show s.val = a.val + b.val from hs, map_add])
    show (realEquiv N.R).symm (ψ (elemEquiv hF s)) = (realEquiv N.R).symm (ψ (elemEquiv hF a)) +
      (realEquiv N.R).symm (ψ (elemEquiv hF b))
    rw [this, map_add, map_add]
  · have : elemEquiv hF p = elemEquiv hF a * elemEquiv hF b := Subtype.ext (by
      show complexEquiv N p.val = complexEquiv N a.val * complexEquiv N b.val
      rw [show p.val = a.val * b.val from hp, map_mul])
    show (realEquiv N.R).symm (ψ (elemEquiv hF p)) = (realEquiv N.R).symm (ψ (elemEquiv hF a)) *
      (realEquiv N.R).symm (ψ (elemEquiv hF b))
    rw [this, map_mul, map_mul]

/-- **Bridge: the book's real places are Mathlib's ring homomorphisms `field hF →+* ℝ`.** -/
noncomputable def realPlaceEquiv : RealPlace N F ≃ (field hF →+* ℝ) where
  toFun τ := realPlaceToRingHom hF τ.val τ.mem
  invFun ψ := ⟨_, isRealPlace_of_ringHom hF ψ⟩
  left_inv τ := Elem.ext' (funext fun a => by
    show (realEquiv N.R).symm (realEquiv N.R (τ.val ((elemEquiv hF).symm (elemEquiv hF a)))) = τ.val a
    rw [Equiv.symm_apply_apply, OrderRingIso.symm_apply_apply])
  right_inv ψ := RingHom.ext fun x => by
    show realEquiv N.R ((realEquiv N.R).symm (ψ (elemEquiv hF ((elemEquiv hF).symm x)))) = ψ x
    rw [OrderRingIso.apply_symm_apply, Equiv.apply_symm_apply]

theorem realPlaceEquiv_apply (τ : RealPlace N F) (a : Elem F) :
    realPlaceEquiv hF τ (elemEquiv hF a) = realEquiv N.R (τ.val a) := by
  show realEquiv N.R (τ.val ((elemEquiv hF).symm (elemEquiv hF a))) = _
  rw [Equiv.symm_apply_apply]

/-- Ring homomorphisms to `ℝ` are the real complex embeddings. -/
def ringHomRealEquiv (K : Type) [Field K] :
    (K →+* ℝ) ≃ {φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} where
  toFun ψ := ⟨Complex.ofRealHom.comp ψ, by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext x
    simp⟩
  invFun φ := φ.2.embedding
  left_inv ψ := by
    ext x
    simp [NumberField.ComplexEmbedding.IsReal.embedding]
  right_inv φ := Subtype.ext (RingHom.ext fun x => φ.2.coe_embedding_apply x)

/-- **Bridge: the book's real places are Mathlib's real infinite places** `{w : InfinitePlace K // w.IsReal}`
(for a real place `τ`, the place `|τ(·)|`). -/
noncomputable def realPlaceEquivInfinitePlace :
    RealPlace N F ≃ {w : NumberField.InfinitePlace (field hF) // w.IsReal} :=
  ((realPlaceEquiv hF).trans (ringHomRealEquiv _)).trans NumberField.InfinitePlace.mkReal

end Places

end Bridges

end TheoryLayer.Proofs.NumberFields
