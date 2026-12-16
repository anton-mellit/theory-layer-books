import Mathlib

/-!
# Invariant functionals and bounded integrals on locally compact groups

Untrusted proof code, a helper of `TheoryLayer.Proofs.FunctionsOnPowers`, stated in Mathlib's terms only.

* `exists_eq_mul_integral`: on a locally compact Hausdorff group, a positive linear functional `Λ` on `C_c(X, ℝ)`
  which is invariant under left translation is a non-negative multiple of the integral for a Haar measure. Route: the
  Riesz–Markov–Kakutani theorem (`RealRMK.rieszMeasure`) gives a regular measure with the integrals `Λ`; it is left
  invariant (`Measure.ext_of_integral_eq_on_compactlySupported`), so Mathlib's uniqueness of left invariant measures
  (`integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport`) applies. This is the argument of
  `FunctionsOnGroups/HaarUnique.lean`, for an arbitrary group.
* `BddM μ w`: the integrals `∫ ψ dμ` of the continuous functions `ψ` with compact support and `0 ≤ ψ ≤ w` are bounded
  above (the bound `Bdd` of `FunctionsOnGroups/Linear.lean`, for an arbitrary measure). It is preserved by sums of
  continuous non-negative functions, non-negative multiples and left translation; an integrable `w` has it
  (`bddM_of_integrable`), and conversely a continuous non-negative `w` with it is integrable on a σ-compact locally
  compact Hausdorff space (`integrable_of_bddM`: cut-off functions equal to `1` on the sets of `compactCovering`, and
  Fatou's lemma).
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnPowers

open MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported

/-! ## Invariant positive functionals -/

section Haar

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- The Riesz measure of a positive functional invariant under left translation is left invariant. -/
theorem isMulLeftInvariant_rieszMeasure (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hinv : ∀ (g : X) (f f' : C_c(X, ℝ)), (∀ x, f' x = f (g * x)) → Λ f' = Λ f) :
    (RealRMK.rieszMeasure Λ).IsMulLeftInvariant := by
  set μ := RealRMK.rieszMeasure Λ
  refine ⟨fun g => ?_⟩
  have hreg : (Measure.map (Homeomorph.mulLeft g) μ).Regular := Measure.Regular.map _
  have e : (Measure.map (g * ·) μ) = Measure.map (Homeomorph.mulLeft g) μ := rfl
  rw [e]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  show ∫ x, f x ∂Measure.map (Homeomorph.mulLeft g).toMeasurableEquiv μ = _
  rw [integral_map_equiv (Homeomorph.mulLeft g).toMeasurableEquiv]
  let f' : C_c(X, ℝ) :=
    ⟨⟨fun x => f (g * x), f.continuous.comp (Homeomorph.mulLeft g).continuous⟩,
      f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g)⟩
  show ∫ x, f' x ∂μ = ∫ x, f x ∂μ
  rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
  exact hinv g f f' fun _ => rfl

/-- **A positive functional invariant under left translation is a multiple of the Haar integral.** -/
theorem exists_eq_mul_integral (μ : Measure X) [μ.IsHaarMeasure] (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (hinv : ∀ (g : X) (f f' : C_c(X, ℝ)), (∀ x, f' x = f (g * x)) → Λ f' = Λ f) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ f : C_c(X, ℝ), Λ f = a * ∫ x, f x ∂μ := by
  have := isMulLeftInvariant_rieszMeasure Λ hinv
  refine ⟨(haarScalarFactor (RealRMK.rieszMeasure Λ) μ : ℝ), NNReal.coe_nonneg _, fun f => ?_⟩
  have h1 : ∫ x, f x ∂RealRMK.rieszMeasure Λ = ∫ x, f x ∂(haarScalarFactor (RealRMK.rieszMeasure Λ) μ • μ) :=
    integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport (RealRMK.rieszMeasure Λ) μ f.continuous
      f.hasCompactSupport
  rw [integral_smul_nnreal_measure, RealRMK.integral_rieszMeasure] at h1
  rw [h1, NNReal.smul_def, smul_eq_mul]

end Haar

/-! ## Bounded integrals of minorants -/

section Bdd

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)

/-- **`w` has bounded integrals from below**: the integrals `∫ ψ dμ`, over continuous `ψ` with compact support and
`0 ≤ ψ ≤ w`, are bounded above. -/
def BddM (w : X → ℝ) : Prop :=
  ∃ M : ℝ, ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ g, 0 ≤ ψ g ∧ ψ g ≤ w g) → ∫ g, ψ g ∂μ ≤ M

variable {μ}

theorem bddM_mono {w w' : X → ℝ} (hle : ∀ g, w g ≤ w' g) (h : BddM μ w') : BddM μ w := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun ψ hψc hψs hψ => hM ψ hψc hψs fun g => ⟨(hψ g).1, (hψ g).2.trans (hle g)⟩⟩

variable (μ) in
theorem bddM_zero : BddM μ (fun _ => 0) := by
  refine ⟨0, fun ψ _ _ hψ => ?_⟩
  have : ψ = fun _ => 0 := funext fun g => le_antisymm (hψ g).2 (hψ g).1
  subst this
  simp

theorem bddM_smul {w : X → ℝ} (c : ℝ) (hc0 : 0 ≤ c) (h : BddM μ w) : BddM μ (fun g => c * w g) := by
  rcases hc0.eq_or_lt with rfl | hpos
  · exact bddM_mono (fun g => by simp) (bddM_zero μ)
  obtain ⟨M, hM⟩ := h
  refine ⟨c * M, fun ψ hψc hψs hψ => ?_⟩
  have h1 := hM (fun g => c⁻¹ * ψ g) (continuous_const.mul hψc) (hψs.mul_left)
    (fun g => ⟨mul_nonneg (inv_nonneg.2 hpos.le) (hψ g).1, (inv_mul_le_iff₀ hpos).2 (hψ g).2⟩)
  rw [integral_const_mul] at h1
  calc ∫ g, ψ g ∂μ = c * (c⁻¹ * ∫ g, ψ g ∂μ) := by field_simp
    _ ≤ c * M := mul_le_mul_of_nonneg_left h1 hpos.le

theorem bddM_add [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] {w w' : X → ℝ} (hw : Continuous w)
    (hw0 : ∀ g, 0 ≤ w g) (hw'0 : ∀ g, 0 ≤ w' g) (h : BddM μ w) (h' : BddM μ w') :
    BddM μ (fun g => w g + w' g) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨M', hM'⟩ := h'
  refine ⟨M + M', fun ψ hψc hψs hψ => ?_⟩
  set ψ1 : X → ℝ := fun g => min (ψ g) (w g) with hψ1
  have h1c : Continuous ψ1 := hψc.min hw
  have h1s : HasCompactSupport ψ1 := by
    refine hψs.mono fun g hg h0 => hg ?_
    simp only [hψ1, h0]
    exact min_eq_left (hw0 g)
  have h2c : Continuous (fun g => ψ g - ψ1 g) := hψc.sub h1c
  have h2s : HasCompactSupport (fun g => ψ g - ψ1 g) := hψs.sub h1s
  have e : ∫ g, ψ g ∂μ = ∫ g, ψ1 g ∂μ + ∫ g, (ψ g - ψ1 g) ∂μ := by
    rw [← integral_add (h1c.integrable_of_hasCompactSupport h1s) (h2c.integrable_of_hasCompactSupport h2s)]
    congr 1
    funext g
    ring
  have b1 := hM ψ1 h1c h1s fun g => ⟨le_min (hψ g).1 (hw0 g), min_le_right _ _⟩
  have b2 := hM' _ h2c h2s fun g => by
    refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
    rcases le_total (ψ g) (w g) with hle | hle
    · simp only [hψ1, min_eq_left hle, sub_self]
      exact hw'0 g
    · simp only [hψ1, min_eq_right hle]
      linarith [(hψ g).2]
  linarith

theorem bddM_translate [Group X] [IsTopologicalGroup X] [MeasurableMul X] [μ.IsMulLeftInvariant] {w : X → ℝ}
    (k : X) (h : BddM μ w) : BddM μ (fun g => w (k * g)) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun ψ hψc hψs hψ => ?_⟩
  have h1 := hM (fun g => ψ (k⁻¹ * g)) (hψc.comp (continuous_const.mul continuous_id))
    (hψs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)) fun g => by
      refine ⟨(hψ _).1, ?_⟩
      have := (hψ (k⁻¹ * g)).2
      simp only [mul_inv_cancel_left] at this
      exact this
  rwa [integral_mul_left_eq_self (fun g => ψ g) k⁻¹] at h1

/-- **An integrable function has bounded integrals from below.** -/
theorem bddM_of_integrable [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] {w : X → ℝ}
    (hw : Integrable w μ) : BddM μ w :=
  ⟨∫ g, w g ∂μ, fun _ hψc hψs hψ =>
    integral_mono (hψc.integrable_of_hasCompactSupport hψs) hw fun g => (hψ g).2⟩

/-- **A continuous non-negative function with bounded integrals from below is integrable**, on a σ-compact locally
compact Hausdorff space: with cut-off functions `χ_n` equal to `1` on the `n`-th set of `compactCovering`, the
functions `χ_n w` tend to `w` (they are eventually equal at every point), and Fatou's lemma bounds `∫⁻ w`. -/
theorem integrable_of_bddM [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasureOnCompacts μ] {w : X → ℝ} (hwc : Continuous w) (hw0 : ∀ g, 0 ≤ w g) (h : BddM μ w) :
    Integrable w μ := by
  obtain ⟨M, hM⟩ := h
  have hχ : ∀ n : ℕ, ∃ χ : C(X, ℝ), Set.EqOn χ 1 (compactCovering X n) ∧ HasCompactSupport χ ∧
      ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun n => by
    obtain ⟨χ, h1, -, h3, h4⟩ := exists_continuous_one_zero_of_isCompact (isCompact_compactCovering X n)
      isClosed_empty (Set.disjoint_empty _)
    exact ⟨χ, h1, h3, h4⟩
  choose χ hχ1 hχs hχI using hχ
  set ψ : ℕ → X → ℝ := fun n x => χ n x * w x with hψdef
  have hψc : ∀ n, Continuous (ψ n) := fun n => (χ n).continuous.mul hwc
  have hψs : ∀ n, HasCompactSupport (ψ n) := fun n => (hχs n).mul_right
  have hψ : ∀ n x, 0 ≤ ψ n x ∧ ψ n x ≤ w x := fun n x =>
    ⟨mul_nonneg (hχI n x).1 (hw0 x), mul_le_of_le_one_left (hw0 x) (hχI n x).2⟩
  have hint : ∀ n, Integrable (ψ n) μ := fun n => (hψc n).integrable_of_hasCompactSupport (hψs n)
  have hlim : ∀ x, ∀ᶠ n in Filter.atTop, ENNReal.ofReal (ψ n x) = ENNReal.ofReal (w x) := fun x => by
    have hx : x ∈ ⋃ n, compactCovering X n := by
      rw [iUnion_compactCovering]
      exact Set.mem_univ x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    refine Filter.eventually_atTop.2 ⟨n, fun m hm => ?_⟩
    have h1 : χ m x = 1 := hχ1 m (compactCovering_subset X hm hn)
    simp only [hψdef, h1, one_mul]
  refine ⟨hwc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hw0)]
  calc ∫⁻ x, ENNReal.ofReal (w x) ∂μ = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (ψ n x)) Filter.atTop ∂μ := by
        congr 1
        funext x
        rw [Filter.liminf_congr (hlim x), Filter.liminf_const]
    _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (ψ n x) ∂μ) Filter.atTop :=
        lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp (hψc n).measurable
    _ ≤ ENNReal.ofReal M := Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (Filter.Eventually.of_forall fun x => (hψ n x).1)]
        exact ENNReal.ofReal_le_ofReal (hM _ (hψc n) (hψs n) (hψ n)))
    _ < ⊤ := ENNReal.ofReal_lt_top

end Bdd

end TheoryLayer.Proofs.FunctionsOnPowers
