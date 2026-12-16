import Mathlib
import TheoryLayer.Books.NumberFields
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.AlgebraicNumbers
import TheoryLayer.Proofs.NumberFields.Complex
import TheoryLayer.Proofs.NumberFields.Bridge

/-!
# Proofs for the book `TheoryLayer.Books.NumberFields`

Untrusted proof code. The book assumes the claims of the books `AlgebraicNumbers`, `Fields` and `Arithmetic`; they
are provided from their proofs. The bridges to Mathlib are in `TheoryLayer.Proofs.NumberFields.Bridge` (number fields
are finite-dimensional `IntermediateField ℚ ℂ`, the degree is `Module.finrank`, algebraic integers are `IsIntegral ℤ`,
the ring of integers is `𝓞`, totally real fields and real places are Mathlib's) and in
`TheoryLayer.Proofs.NumberFields.Complex` (Mathlib only). This file adds the bridge for CM fields:

* `isCMField_iff`: `IsCMField N E ↔ IsNumberField N E ∧ NumberField.IsCMField (field hE)`: the book's CM fields are
  Mathlib's CM fields (totally complex quadratic extensions of their maximal real subfield). A subfield of `ℂ` which
  is CM in Mathlib's sense is automatically stable under complex conjugation, since Mathlib's complex conjugation of
  a CM field is the restriction of that of `ℂ` for every embedding (`complexEmbedding_complexConj`).

The claims:

* `integersSubring`, `integersConj`: `IsIntegral.add`, `.mul`, `.neg`, `.map`;
* `degreeExistsUnique`: the degree is `finrank ℚ (field hE)`;
* `fixedFieldTotallyReal`: `σ z = σ z̄ = conj (σ z)` for `z ∈ E⁺`; `finrank_eq_two_mul` for the degree;
* `realPlaceExtends`: `exists_ringEquiv_of_ringHom` (Steinitz);
* `realPlacesFinite`: `realPlaceEquiv` and the finiteness of the complex embeddings of a number field;
* `realPlacesCount`: `card_ringHom_real` and `realPlaceEquiv`.
-/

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
open TheoryLayer.Proofs.AlgebraicNumbers (complexEquiv_toC complexEquiv_conj complexEquiv_injective
  isAutomorphism_iff)
open TheoryLayer.Proofs.UnitaryGroup1 (conj_conj)
open Module

section Claims

variable (N : NumberSystem)

/-- `field hE` of a number field is finite-dimensional. -/
theorem finiteDimensional {E : Subset N.C} (hE : IsNumberField N E) : FiniteDimensional ℚ (field hE.isSubfield) :=
  (isNumberField_iff hE.isSubfield).1 hE

theorem integersSubring : TheoryLayer.NumberFields.IntegersSubring N := by
  intro E hE
  have hS := hE.isSubfield
  refine ⟨fun n => (mem_integers_iff E _).2 ⟨toC_mem hS n, ?_⟩, fun a b ha hb => ⟨?_, ?_⟩, fun a ha => ?_⟩
  · rw [complexEquiv_toC]
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := intEquiv N.Z n))
  · obtain ⟨ha1, ha2⟩ := (mem_integers_iff E a).1 ha
    obtain ⟨hb1, hb2⟩ := (mem_integers_iff E b).1 hb
    refine (mem_integers_iff E _).2 ⟨hS.add_mem _ _ ha1 hb1, ?_⟩
    show IsIntegral ℤ (complexEquiv N (a + b))
    rw [map_add]; exact ha2.add hb2
  · obtain ⟨ha1, ha2⟩ := (mem_integers_iff E a).1 ha
    obtain ⟨hb1, hb2⟩ := (mem_integers_iff E b).1 hb
    refine (mem_integers_iff E _).2 ⟨hS.mul_mem _ _ ha1 hb1, ?_⟩
    show IsIntegral ℤ (complexEquiv N (a * b))
    rw [map_mul]; exact ha2.mul hb2
  · obtain ⟨ha1, ha2⟩ := (mem_integers_iff E a).1 ha
    refine (mem_integers_iff E _).2 ⟨hS.neg_mem _ ha1, ?_⟩
    show IsIntegral ℤ (complexEquiv N (-a))
    rw [map_neg]; exact ha2.neg

theorem integersConj : TheoryLayer.NumberFields.IntegersConj N := by
  intro E hE a ha
  obtain ⟨ha1, ha2⟩ := (mem_integers_iff E a).1 ha
  refine (mem_integers_iff E _).2 ⟨hE.conj_mem a ha1, ?_⟩
  rw [complexEquiv_conj]
  exact ha2.map ((starRingEnd ℂ).toIntAlgHom)

theorem degreeExistsUnique : TheoryLayer.NumberFields.DegreeExistsUnique N := fun _ hE =>
  ⟨_, (isDegree_iff hE.isSubfield hE _).2 rfl, fun _ hy => (isDegree_iff hE.isSubfield hE _).1 hy⟩

/-- For a CM field `E`, the image of `E` is stable under complex conjugation and not fixed by it, and the image of
`E⁺` is its fixed field. -/
theorem cm_field_facts {E : Subset N.C} (hE : IsCMField N E) :
    (∀ x ∈ field hE.isNumberField.isSubfield, star x ∈ field hE.isNumberField.isSubfield) ∧
      (∃ x ∈ field hE.isNumberField.isSubfield, star x ≠ x) := by
  have hS := hE.isNumberField.isSubfield
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [mem_field_iff] at hx ⊢
    have h := hE.conj_mem _ hx
    rwa [← complexEquiv_symm_apply_apply (conj _), complexEquiv_conj, complexEquiv_apply_symm_apply] at h
  · obtain ⟨z, hz, hne⟩ := hE.conj_ne
    refine ⟨complexEquiv N z, (complexEquiv_mem_field hS z).2 hz, fun h => hne ?_⟩
    apply complexEquiv_injective
    rw [complexEquiv_conj]; exact h

theorem fixedFieldTotallyReal : TheoryLayer.NumberFields.FixedFieldTotallyReal N := by
  intro E hE
  have hS := hE.isNumberField.isSubfield
  have hfix := isSubfield_fixedField hS
  have := finiteDimensional N hE.isNumberField
  have hle : field hfix ≤ field hS := fun x hx => ((mem_field_fixedField_iff hS hfix x).1 hx).1
  have hfin : FiniteDimensional ℚ (field hfix) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle)
  have hN : IsNumberField N (fixedField N E) := (isNumberField_iff hfix).2 hfin
  refine ⟨⟨hN, fun σ hσ z hz => ?_⟩, fun n hn => ?_⟩
  · have h1 : σ (conj z) = conj (σ z) := hE.conj_comm σ hσ z hz.1
    rw [hz.2] at h1
    have h2 := congrArg TheoryLayer.Numbers.Complex.im h1
    have h3 : (σ z).im = -(σ z).im := h2
    show (σ z).im = 0
    linarith
  · obtain ⟨hK, hne⟩ := cm_field_facts N hE
    have h2 := finrank_eq_two_mul (field hS) (field hfix) hK hne (mem_field_fixedField_iff hS hfix)
    rw [isDegree_iff hfix hN] at hn
    rw [isDegree_iff hS hE.isNumberField, h2]
    show n + n = _
    rw [hn]
    push_cast
    ring

theorem realPlaceExtends : TheoryLayer.NumberFields.RealPlaceExtends N := by
  intro F τ hF hτ
  have hS := hF.isSubfield
  have := (isNumberField_iff hS).1 hF
  let ψ : field hS →+* ℂ := Complex.ofRealHom.comp (realPlaceEquiv hS ⟨τ, hτ⟩)
  obtain ⟨σ', hσ'⟩ := exists_ringEquiv_of_ringHom (field hS) ψ
  let σ : N.C → N.C := fun z => (complexEquiv N).symm (σ' (complexEquiv N z))
  refine ⟨σ, (isAutomorphism_iff σ).2 ⟨σ', fun z => complexEquiv_apply_symm_apply _⟩, fun z => ?_⟩
  apply complexEquiv_injective
  show complexEquiv N ((complexEquiv N).symm (σ' (complexEquiv N z.val))) = _
  rw [complexEquiv_apply_symm_apply, complexEquiv_ofReal]
  have := hσ' (elemEquiv hS z)
  rw [elemEquiv_apply] at this
  rw [this]
  show ((realPlaceEquiv hS ⟨τ, hτ⟩ (elemEquiv hS z) : ℝ) : ℂ) = _
  rw [realPlaceEquiv_apply]

/-- **A number field has finitely many real places**: they are the ring homomorphisms `field hF →+* ℝ`
(`realPlaceEquiv`), which embed into the finitely many complex embeddings of the number field `field hF`. -/
theorem realPlacesFinite : TheoryLayer.NumberFields.RealPlacesFinite N := by
  intro F hN
  have hS := hN.isSubfield
  have := (isNumberField_iff hS).1 hN
  have := numberField (field hS)
  have hfin : _root_.Finite (field hS →+* ℝ) :=
    Finite.of_injective (fun ψ : field hS →+* ℝ => Complex.ofRealHom.comp ψ) fun ψ ψ' h =>
      RingHom.ext fun x => Complex.ofReal_injective (RingHom.congr_fun h x)
  have : _root_.Finite (RealPlace N F) := Finite.of_equiv _ (realPlaceEquiv hS).symm
  exact isFinite_of_finite _

theorem realPlacesCount : TheoryLayer.NumberFields.RealPlacesCount N := by
  intro F n hF hn
  have hN := hF.1
  have hS := hN.isSubfield
  have := (isNumberField_iff hS).1 hN
  have hreal := (forall_automorphism_im_iff hS).1 hF.2
  have hcard := card_ringHom_real (field hS) hreal
  rw [isDegree_iff hS hN] at hn
  have := numberField (field hS)
  have hfin : _root_.Finite (field hS →+* ℝ) :=
    Finite.of_injective (fun ψ : field hS →+* ℝ => Complex.ofRealHom.comp ψ) fun ψ ψ' h =>
      RingHom.ext fun x => Complex.ofReal_injective (RingHom.congr_fun h x)
  have : _root_.Finite (RealPlace N F) := Finite.of_equiv _ (realPlaceEquiv hS).symm
  rw [TheoryLayer.Proofs.Sets.hasSize_iff_card, Nat.card_congr (realPlaceEquiv hS), hcard]
  exact ⟨this, hn⟩

end Claims

/-! ## CM fields -/

section CM

variable {N : NumberSystem} {E : Subset N.C}

/-- For a CM field of the book, every automorphism of `ℂ` commutes with complex conjugation on `field hE`. -/
theorem cm_comm (hE : IsCMField N E) (σ : ℂ ≃+* ℂ) (x : ℂ) (hx : x ∈ field hE.isNumberField.isSubfield) :
    σ (star x) = star (σ x) := by
  let s : N.C → N.C := fun z => (complexEquiv N).symm (σ (complexEquiv N z))
  have hs : IsAutomorphism N s := (isAutomorphism_iff s).2 ⟨σ, fun z => complexEquiv_apply_symm_apply _⟩
  have h := hE.conj_comm s hs _ ((mem_field_iff _ x).1 hx)
  have h2 := congrArg (complexEquiv N) h
  simp only [s, complexEquiv_apply_symm_apply, complexEquiv_conj] at h2
  exact h2

/-- For a CM field of the book, the maximal real subfield of Mathlib consists of the elements fixed by complex
conjugation. -/
theorem mem_maximalRealSubfield_iff_star (hE : IsCMField N E) (x : field hE.isNumberField.isSubfield) :
    x ∈ NumberField.maximalRealSubfield (field hE.isNumberField.isSubfield) ↔ star (x : ℂ) = x := by
  have := finiteDimensional N hE.isNumberField
  rw [NumberField.mem_maximalRealSubfield_iff]
  constructor
  · intro h
    exact h ((field hE.isNumberField.isSubfield).val : field hE.isNumberField.isSubfield →+* ℂ)
  · intro h φ
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_ringHom _ φ
    rw [← hσ, ← cm_comm hE σ x x.2, h]

/-- A CM field of the book is totally complex. -/
theorem isTotallyComplex (hE : IsCMField N E) :
    NumberField.IsTotallyComplex (field hE.isNumberField.isSubfield) := by
  have := finiteDimensional N hE.isNumberField
  obtain ⟨hK, w0, hw0K, hw0⟩ := cm_field_facts N hE
  refine ⟨fun w => NumberField.InfinitePlace.not_isReal_iff_isComplex.1 fun hw => ?_⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff] at hw
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_ringHom _ w.embedding
  let δ : field hE.isNumberField.isSubfield := ⟨w0 - star w0, IntermediateField.sub_mem _ hw0K (hK w0 hw0K)⟩
  have h1 := RingHom.congr_fun hw δ
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hσ, starRingEnd_apply, ← cm_comm hE σ _ δ.2] at h1
  have hδ : star (δ : ℂ) = -(δ : ℂ) := by
    show star (w0 - star w0) = -(w0 - star w0)
    rw [star_sub, star_star]; ring
  rw [hδ, map_neg] at h1
  have h2 : σ (δ : ℂ) = 0 := by linear_combination -h1 / 2
  rw [map_eq_zero_iff _ σ.injective] at h2
  apply hw0
  have h3 : w0 - star w0 = 0 := h2
  linear_combination -h3

/-- A CM field of the book is a quadratic extension of its maximal real subfield. -/
theorem isQuadraticExtension (hE : IsCMField N E) :
    Algebra.IsQuadraticExtension (NumberField.maximalRealSubfield (field hE.isNumberField.isSubfield))
      (field hE.isNumberField.isSubfield) := by
  have := finiteDimensional N hE.isNumberField
  set K := field hE.isNumberField.isSubfield with hKdef
  set M := NumberField.maximalRealSubfield K with hMdef
  obtain ⟨hK, w0, hw0K, hw0⟩ := cm_field_facts N hE
  let δ : K := ⟨w0 - star w0, IntermediateField.sub_mem _ hw0K (hK w0 hw0K)⟩
  have hδs : star (δ : ℂ) = -(δ : ℂ) := by
    show star (w0 - star w0) = -(w0 - star w0)
    rw [star_sub, star_star]; ring
  have hδ0 : (δ : ℂ) ≠ 0 := fun h => hw0 (by
    have h3 : w0 - star w0 = 0 := h
    linear_combination -h3)
  have hreal : ∀ m : M, star ((m : K) : ℂ) = ((m : K) : ℂ) := fun m =>
    (mem_maximalRealSubfield_iff_star hE m).1 m.2
  have hli : LinearIndependent M ![(1 : K), δ] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : ((s : K) : ℂ) + ((t : K) : ℂ) * δ = 0 := by
      have := congrArg (fun y : K => (y : ℂ)) hst
      simp only [Algebra.smul_def, mul_one, IntermediateField.coe_add, IntermediateField.coe_mul,
        IntermediateField.coe_zero] at this
      exact this
    have h2 : ((s : K) : ℂ) - ((t : K) : ℂ) * δ = 0 := by
      have := congrArg star h1
      rw [star_add, star_mul', hreal s, hreal t, hδs, star_zero] at this
      linear_combination this
    have hs : ((s : K) : ℂ) = 0 := by linear_combination (h1 + h2) / 2
    have ht : ((t : K) : ℂ) * δ = 0 := by linear_combination (h1 - h2) / 2
    have ht' : ((t : K) : ℂ) = 0 := (mul_eq_zero.1 ht).resolve_right hδ0
    exact ⟨Subtype.ext (Subtype.ext hs), Subtype.ext (Subtype.ext ht')⟩
  have hsp : ⊤ ≤ Submodule.span M (Set.range ![(1 : K), δ]) := by
    intro z _
    rw [Submodule.mem_span_range_iff_exists_fun]
    have hzs : star (z : ℂ) ∈ K := hK z z.2
    let a : K := ⟨((z : ℂ) + star (z : ℂ)) / 2, K.div_mem (K.add_mem z.2 hzs) (by exact_mod_cast natCast_mem K 2)⟩
    let b : K := ⟨((z : ℂ) - star (z : ℂ)) / (2 * δ), K.div_mem (K.sub_mem z.2 hzs)
      (K.mul_mem (by exact_mod_cast natCast_mem K 2) δ.2)⟩
    have ha : a ∈ M := (mem_maximalRealSubfield_iff_star hE a).2 (by
      show star (((z : ℂ) + star (z : ℂ)) / 2) = ((z : ℂ) + star (z : ℂ)) / 2
      rw [star_div₀, star_add, star_star, add_comm]; norm_num)
    have hb : b ∈ M := (mem_maximalRealSubfield_iff_star hE b).2 (by
      show star (((z : ℂ) - star (z : ℂ)) / (2 * δ)) = ((z : ℂ) - star (z : ℂ)) / (2 * δ)
      rw [star_div₀, star_sub, star_star, star_mul', hδs]
      have : star (2 : ℂ) = 2 := by norm_num
      rw [this]
      field_simp
      ring)
    refine ⟨![⟨a, ha⟩, ⟨b, hb⟩], ?_⟩
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, IntermediateField.coe_add,
      IntermediateField.coe_mul, mul_one]
    show ((z : ℂ) + star (z : ℂ)) / 2 + ((z : ℂ) - star (z : ℂ)) / (2 * δ) * δ = z
    field_simp
    ring
  let bas := Basis.mk hli hsp
  have : Module.Free M K := Module.Free.of_basis bas
  exact { finrank_eq_two' := by rw [Module.finrank_eq_card_basis bas, Fintype.card_fin] }

/-- **Bridge: the book's CM fields are Mathlib's CM fields** (`NumberField.IsCMField`: totally complex quadratic
extensions of their maximal real subfield). -/
theorem isCMField_iff (hE : IsSubfield N E) :
    IsCMField N E ↔ IsNumberField N E ∧ NumberField.IsCMField (field hE) := by
  constructor
  · intro h
    have := isTotallyComplex h
    have := isQuadraticExtension h
    exact ⟨h.isNumberField, ⟨⟩⟩
  · rintro ⟨hN, hCM⟩
    have := (isNumberField_iff hE).1 hN
    have hconj : ∀ y : field hE,
        ((NumberField.IsCMField.complexConj (field hE) y : field hE) : ℂ) = star (y : ℂ) := fun y => by
      have := NumberField.IsCMField.complexEmbedding_complexConj (field hE)
        ((field hE).val : field hE →+* ℂ) y
      rw [starRingEnd_apply] at this
      exact this
    refine ⟨hN, fun z hz => ?_, ?_, fun σ hσ z hz => ?_⟩
    · show E (conj z)
      rw [← complexEquiv_mem_field hE, complexEquiv_conj, ← hconj ⟨_, (complexEquiv_mem_field hE z).2 hz⟩]
      exact (NumberField.IsCMField.complexConj (field hE) _).2
    · by_contra hne
      push Not at hne
      apply NumberField.IsCMField.complexConj_ne_one (field hE)
      ext y
      show ((NumberField.IsCMField.complexConj (field hE) y : field hE) : ℂ) = y
      rw [hconj]
      have := hne ((complexEquiv N).symm y) y.2
      rw [← (complexEquiv N).injective.eq_iff, complexEquiv_conj, complexEquiv_apply_symm_apply] at this
      exact this
    · obtain ⟨τ, hτ⟩ := (isAutomorphism_iff σ).1 hσ
      apply complexEquiv_injective
      rw [hτ, complexEquiv_conj, complexEquiv_conj, hτ]
      let y : field hE := ⟨_, (complexEquiv_mem_field hE z).2 hz⟩
      have := NumberField.IsCMField.complexEmbedding_complexConj (field hE)
        ((τ : ℂ →+* ℂ).comp ((field hE).val : field hE →+* ℂ)) y
      rw [starRingEnd_apply] at this
      simp only [RingHom.comp_apply] at this
      have e1 : ((field hE).val : field hE →+* ℂ) y = complexEquiv N z := rfl
      have e2 : ((field hE).val : field hE →+* ℂ) (NumberField.IsCMField.complexConj (field hE) y) =
          star (complexEquiv N z) := hconj y
      rw [e1, e2] at this
      exact this

end CM

/-- The claims of the book `TheoryLayer.Books.NumberFields`, under its assumptions (the claims of the book
`AlgebraicNumbers`). -/
theorem claims : TheoryLayer.NumberFields.Claims :=
  { TheoryLayer.Proofs.AlgebraicNumbers.claims with
    integersSubring := integersSubring
    integersConj := integersConj
    degreeExistsUnique := degreeExistsUnique
    fixedFieldTotallyReal := fixedFieldTotallyReal
    realPlaceExtends := realPlaceExtends
    realPlacesFinite := realPlacesFinite
    realPlacesCount := realPlacesCount }

end TheoryLayer.Proofs.NumberFields
