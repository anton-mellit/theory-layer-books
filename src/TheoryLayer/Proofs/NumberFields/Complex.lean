import Mathlib

/-!
# Number fields inside `ℂ` (Mathlib only)

Untrusted proof code, about Mathlib's objects only; used by `TheoryLayer.Proofs.NumberFields` and
`TheoryLayer.Proofs.FiniteAdeles`. A number field is a finite-dimensional `K : IntermediateField ℚ ℂ`.

* `exists_ringEquiv_extend` (**Steinitz**, copied from `RH.Proofs.Analytic.Places`, which the Theory Layer may not
  import) and `exists_ringEquiv_of_ringHom`: every ring homomorphism `K →+* ℂ` is the restriction of an automorphism
  of `ℂ`.
* `isTotallyReal_iff_forall_ringEquiv`: `K` is totally real (Mathlib's `NumberField.IsTotallyReal`) if and only if
  every automorphism of `ℂ` maps `K` into `ℝ`.
* `card_ringHom_real`: a totally real `K` has `[K : ℚ]` ring homomorphisms `K →+* ℝ`.
* `finrank_eq_two_mul`: if `K` is stable under complex conjugation and not fixed by it, then `[K : ℚ] = 2 [K⁺ : ℚ]`,
  `K⁺` being the fixed field (`K = K⁺ ⊕ δ K⁺` for `δ = w - w̄ ≠ 0`).
* `exists_pos_mul_isIntegral`: every algebraic number has a multiple by a positive integer which is an algebraic
  integer.
* `eq_zero_of_forall_isIntegral_div`: an element `x` of `K` such that `x / n` is an algebraic integer for every
  `n ≥ 1` is `0` (Krull's intersection theorem in the Noetherian domain `𝓞 K`).
-/

namespace TheoryLayer.Proofs.NumberFields

open Cardinal Module NumberField

/-! ## Extending embeddings to automorphisms of `ℂ` -/

/-- **Steinitz.** Let `f : K → ℂ` and `g : K → L` be injective ring maps from a countable nontrivial commutative ring
into `ℂ` and into an algebraically closed field `L` of the cardinality of `ℂ`. Then `g = σ ∘ f` for an isomorphism
`σ : ℂ ≃+* L`. (Copied from `RH.Proofs.Analytic.Places`.) -/
theorem exists_ringEquiv_extend {L K : Type} [Field L] [IsAlgClosed L] [CommRing K] [Countable K]
    [Nontrivial K] (e : #ℂ = #L) (f : K →+* ℂ) (g : K →+* L) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ σ : ℂ ≃+* L, ∀ a, σ (f a) = g a := by
  let _ : Algebra K ℂ := f.toAlgebra
  let _ : Algebra K L := g.toAlgebra
  have : FaithfulSMul K ℂ := (faithfulSMul_iff_algebraMap_injective K ℂ).2 hf
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 hg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K L
  have hK : #K ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hC : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have hL : ℵ₀ < #L := e ▸ hC
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hK hC
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hK hL
  have : #s = #t := by rw [← h1, ← h2, e]
  obtain ⟨eqv⟩ := Cardinal.eq.1 this
  refine ⟨IsAlgClosed.equivOfTranscendenceBasis _ _ eqv hs ht, fun a => ?_⟩
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  have e1 : f a = algebraMap (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap K _ a) := rfl
  have e2 : g a = algebraMap (Algebra.adjoin K (Set.range ((↑) : t → L))) L
      (algebraMap K _ a) := rfl
  rw [e1, e2]
  unfold IsAlgClosed.equivOfTranscendenceBasis
  erw [IsAlgClosure.equivOfEquiv_algebraMap]
  congr 1
  simp [AlgEquiv.commutes]
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

section

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]

/-- A number field is countable. -/
theorem countable_of_finiteDimensional : Countable K :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

/-- A finite-dimensional intermediate field of `ℂ` is a number field of Mathlib. -/
theorem numberField : NumberField K := { }

/-- **Every embedding of a number field into `ℂ` is the restriction of an automorphism of `ℂ`.** -/
theorem exists_ringEquiv_of_ringHom (ψ : K →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ x : K, σ x = ψ x := by
  have := countable_of_finiteDimensional K
  exact exists_ringEquiv_extend rfl (K.val : K →+* ℂ) ψ Subtype.val_injective ψ.injective

/-- **Totally real fields**: `K` is totally real (Mathlib's `IsTotallyReal`) if and only if every automorphism of `ℂ`
maps `K` into `ℝ`. -/
theorem isTotallyReal_iff_forall_ringEquiv :
    IsTotallyReal K ↔ ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ K, (σ x).im = 0 := by
  constructor
  · intro h σ x hx
    have h1 := IsTotallyReal.complexEmbedding_isReal ((σ : ℂ →+* ℂ).comp (K.val : K →+* ℂ))
    have h2 := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h1) ⟨x, hx⟩
    rw [ComplexEmbedding.conjugate_coe_eq] at h2
    exact Complex.conj_eq_iff_im.1 h2
  · intro h
    refine ⟨fun w => ?_⟩
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_ringHom K w.embedding
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq, ← hσ]
    exact Complex.conj_eq_iff_im.2 (h σ x x.2)

/-- **Real embeddings of a totally real field**: if every automorphism of `ℂ` maps `K` into `ℝ`, then `K` has exactly
`[K : ℚ]` ring homomorphisms to `ℝ`. -/
theorem card_ringHom_real (h : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ K, (σ x).im = 0) :
    Nat.card (K →+* ℝ) = finrank ℚ K := by
  have := numberField K
  rw [← NumberField.Embeddings.card K ℂ, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun ψ : K →+* ℝ => Complex.ofRealHom.comp ψ) ⟨fun ψ ψ' hψ => ?_, fun φ => ?_⟩
  · ext x
    exact Complex.ofReal_injective (RingHom.congr_fun hψ x)
  · obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_ringHom K φ
    have hφ : ComplexEmbedding.IsReal φ := by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      rw [ComplexEmbedding.conjugate_coe_eq, ← hσ]
      exact Complex.conj_eq_iff_im.2 (h σ x x.2)
    refine ⟨hφ.embedding, ?_⟩
    ext x
    exact hφ.coe_embedding_apply x

end

/-! ## CM fields: the fixed field of complex conjugation has half the degree -/

/-- **Half the degree.** Let `K` be stable under complex conjugation and not fixed pointwise by it, and let `Kp` be
its fixed field. Then `[K : ℚ] = 2 [Kp : ℚ]`: with `δ = w - w̄ ≠ 0`, the map `(a, b) ↦ a + δ b` is a `ℚ`-linear
bijection `Kp × Kp → K`. -/
theorem finrank_eq_two_mul (K Kp : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hK : ∀ x ∈ K, star x ∈ K)
    (hne : ∃ x ∈ K, star x ≠ x) (hKp : ∀ x, x ∈ Kp ↔ x ∈ K ∧ star x = x) :
    finrank ℚ K = 2 * finrank ℚ Kp := by
  obtain ⟨w, hwK, hw⟩ := hne
  set δ : ℂ := w - star w with hδ
  have hδK : δ ∈ K := K.sub_mem hwK (hK w hwK)
  have hδ0 : δ ≠ 0 := fun h => hw (by rw [hδ, sub_eq_zero] at h; exact h.symm)
  have hδs : star δ = -δ := by rw [hδ, star_sub, star_star]; ring
  have hle : ∀ x, x ∈ Kp → x ∈ K := fun x hx => ((hKp x).1 hx).1
  have hfix : ∀ x, x ∈ Kp → star x = x := fun x hx => ((hKp x).1 hx).2
  have h2K : (2 : ℂ) ∈ K := by exact_mod_cast natCast_mem K 2
  have hKpK : Kp ≤ K := fun x hx => hle x hx
  have : FiniteDimensional ℚ Kp :=
    Module.Finite.of_injective (IntermediateField.inclusion hKpK).toLinearMap
      (IntermediateField.inclusion_injective hKpK)
  let f : (Kp × Kp) →ₗ[ℚ] K :=
    { toFun := fun p => ⟨(p.1 : ℂ) + δ * p.2, K.add_mem (hle _ p.1.2) (K.mul_mem hδK (hle _ p.2.2))⟩
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, IntermediateField.coe_add]
        ring
      map_smul' := fun c p => by
        apply Subtype.ext
        show c • (p.1 : ℂ) + δ * (c • (p.2 : ℂ)) = c • ((p.1 : ℂ) + δ * (p.2 : ℂ))
        rw [Rat.smul_def, Rat.smul_def, Rat.smul_def]
        ring }
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨a, b⟩ h0
      have h1 : (a : ℂ) + δ * b = 0 := congrArg Subtype.val h0
      have h2 : (a : ℂ) - δ * b = 0 := by
        have := congrArg star h1
        rw [star_add, star_mul', hδs, hfix _ a.2, hfix _ b.2, star_zero] at this
        linear_combination this
      have ha : (a : ℂ) = 0 := by linear_combination (h1 + h2) / 2
      have hb : (b : ℂ) = 0 := by
        have : δ * b = 0 := by linear_combination (h1 - h2) / 2
        exact (mul_eq_zero.1 this).resolve_left hδ0
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · rintro ⟨z, hz⟩
      have hsz : star z ∈ K := hK z hz
      have ha : (z + star z) / 2 ∈ Kp := (hKp _).2 ⟨K.div_mem (K.add_mem hz hsz) h2K,
        by rw [star_div₀, star_add, star_star, add_comm]; norm_num⟩
      have hb : (z - star z) / (2 * δ) ∈ Kp := (hKp _).2 ⟨K.div_mem (K.sub_mem hz hsz)
        (K.mul_mem h2K hδK), by
          rw [star_div₀, star_sub, star_star, star_mul', hδs]
          have : star (2 : ℂ) = 2 := by norm_num
          rw [this]
          field_simp
          ring⟩
      refine ⟨(⟨_, ha⟩, ⟨_, hb⟩), Subtype.ext ?_⟩
      show (z + star z) / 2 + δ * ((z - star z) / (2 * δ)) = z
      field_simp
      ring
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_prod]
  ring

/-! ## Algebraic integers -/

/-- Every algebraic number `x` has a multiple `D x`, `D ≥ 1` an integer, which is an algebraic integer. -/
theorem exists_pos_mul_isIntegral {x : ℂ} (hx : IsAlgebraic ℤ x) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : ℂ) * x) := by
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  rw [zsmul_eq_mul] at hy
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rcases Int.natAbs_eq y with h | h <;> rw [h] at hy
  · rwa [Int.cast_natCast] at hy
  · have := hy.neg
    rwa [Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg] at this

/-- `1 / 2` is not an algebraic integer. -/
theorem not_isIntegral_half : ¬ IsIntegral ℤ ((1 : ℂ) / 2) := by
  intro h
  have h' : IsIntegral ℤ (algebraMap ℚ ℂ (1 / 2)) := by simpa using h
  have h'' : IsIntegral ℤ ((1 : ℚ) / 2) :=
    (isIntegral_algHom_iff ((algebraMap ℚ ℂ).toIntAlgHom) (algebraMap ℚ ℂ).injective).1 h'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h''
  have hm' : (m : ℚ) = 1 / 2 := by simpa using hm
  have h2 : (2 * m : ℚ) = 1 := by rw [hm']; norm_num
  have h3 : 2 * m = 1 := by exact_mod_cast h2
  omega

/-- **`⋂ₙ n O_K = 0`**: an element `x` of a number field `K ⊆ ℂ` such that `x / n` is an algebraic integer for every
integer `n ≥ 1` is `0`. (Krull's intersection theorem for the ideal `(2)` of the Noetherian domain `𝓞 K`.) -/
theorem eq_zero_of_forall_isIntegral_div (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {x : ℂ} (hxK : x ∈ K)
    (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ (x / n)) : x = 0 := by
  have := numberField K
  have hint : ∀ y : K, IsIntegral ℤ (y : ℂ) → IsIntegral ℤ y := fun y hy =>
    (isIntegral_algHom_iff ((K.val : K →+* ℂ).toIntAlgHom) Subtype.val_injective).1 hy
  have hx1 : IsIntegral ℤ x := by simpa using h 1 one_pos
  let a : 𝓞 K := ⟨⟨x, hxK⟩, hint ⟨x, hxK⟩ hx1⟩
  have hmem : ∀ k : ℕ, a ∈ (Ideal.span {(2 : 𝓞 K)}) ^ k := fun k => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hk : x / ((2 ^ k : ℕ) : ℂ) ∈ K := K.div_mem hxK (natCast_mem K _)
    have hpos : 0 < 2 ^ k := pow_pos two_pos k
    let b : 𝓞 K := ⟨⟨_, hk⟩, hint ⟨_, hk⟩ (h (2 ^ k) hpos)⟩
    refine ⟨b, ?_⟩
    apply RingOfIntegers.ext; apply Subtype.ext
    show x = (((2 ^ k * b : 𝓞 K) : K) : ℂ)
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_ofNat]
    show x = (2 : ℂ) ^ k * (x / ((2 ^ k : ℕ) : ℂ))
    have : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    field_simp
  have hne : Ideal.span {(2 : 𝓞 K)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    apply not_isIntegral_half
    have h1 : (((2 * v : 𝓞 K) : K) : ℂ) = 1 := by rw [hv]; simp
    have h2 : (((v : 𝓞 K) : K) : ℂ) = 1 / 2 := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat] at h1
      have h1' : (2 : ℂ) * (((v : 𝓞 K) : K) : ℂ) = 1 := h1
      field_simp
      linear_combination h1'
    rw [← h2]
    exact (isIntegral_algHom_iff ((K.val : K →+* ℂ).toIntAlgHom) Subtype.val_injective).2
      (RingOfIntegers.isIntegral_coe v)
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {(2 : 𝓞 K)}) hne
  have ha : a ∈ (⨅ i : ℕ, (Ideal.span {(2 : 𝓞 K)}) ^ i) := Ideal.mem_iInf.2 hmem
  rw [hbot, Ideal.mem_bot] at ha
  have h0 : ((a : K) : ℂ) = 0 := by rw [ha]; simp
  exact h0

end TheoryLayer.Proofs.NumberFields
