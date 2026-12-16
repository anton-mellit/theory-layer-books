import Mathlib

/-!
# Regularity and holomorphy lemmas on `ℂ` (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.Examples.BoundedSupport`. No book is involved here.

* `hasFDerivAt_of_partial`: a function `F` on `ℂ = ℝ²` whose partial derivative `p` in the imaginary direction exists
  near `0` and is continuous at `0`, and whose restriction to the real axis is differentiable at `0`, is (Fréchet)
  differentiable at `0` (the classical "one continuous partial" argument, by the mean value theorem).
* `hasDerivAt_of_hasFDerivAt_real`, `hasStrictDerivAt_of_hasStrictFDerivAt_real`: a real derivative which is
  multiplication by a complex number `c` is the complex derivative `c`.
* `hasDerivAt_of_comp`: if `h ∘ z = F`, `z` has a non-zero strict complex derivative at `0` and `F` a complex
  derivative at `0`, then `h` has a complex derivative at `z 0` (inverse function theorem).
* `eq_zero_of_differentiable_ball`: the identity theorem on the unit disk.
-/

namespace TheoryLayer.Proofs.Examples.Regularity

open scoped Topology
open Filter Asymptotics

/-- **One continuous partial derivative.** -/
theorem hasFDerivAt_of_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E} {p : ℂ → E}
    {q : E} (hp : ∀ᶠ τ in 𝓝 (0 : ℂ), HasDerivAt (fun s : ℝ => F ⟨τ.re, s⟩) (p τ) τ.im)
    (hpc : ContinuousAt p 0) (hq : HasDerivAt (fun s : ℝ => F (s : ℂ)) q 0) :
    HasFDerivAt F (Complex.reCLM.smulRight q + Complex.imCLM.smulRight (p 0)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c / 2 := by positivity
  -- the real axis
  have hq' := (hasDerivAt_iff_isLittleO_nhds_zero.1 hq).def hε
  have hq'' : ∀ᶠ τ : ℂ in 𝓝 0, ‖F ((0 + τ.re : ℝ) : ℂ) - F ((0 : ℝ) : ℂ) - τ.re • q‖ ≤ c / 2 * ‖τ.re‖ := by
    have ht : Tendsto Complex.re (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using Complex.continuous_re.tendsto (0 : ℂ)
    exact ht.eventually hq'
  -- the imaginary direction
  have hpc' : ∀ᶠ τ in 𝓝 (0 : ℂ), ‖p τ - p 0‖ ≤ c / 2 := by
    have := hpc.eventually (Metric.closedBall_mem_nhds (p 0) hε)
    filter_upwards [this] with τ hτ
    rwa [dist_eq_norm] at hτ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hp.and hpc')
  filter_upwards [hq'', Metric.ball_mem_nhds (0 : ℂ) hδ] with τ hτ1 hτ2
  rw [Metric.mem_ball, dist_zero_right] at hτ2
  simp only [zero_add, Complex.ofReal_zero] at hτ1 ⊢
  -- the mean value theorem on the segment from `τ.re` to `τ`
  set g : ℝ → E := fun s => F ⟨τ.re, s⟩ - s • p 0 with hg
  have hmem : ∀ s ∈ Set.uIcc 0 τ.im, (⟨τ.re, s⟩ : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ hτ2
    have hs' : |s| ≤ |τ.im| := by
      rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    apply Real.sqrt_le_sqrt
    have := sq_le_sq.2 hs'
    simp only at this ⊢
    linarith
  have hderiv : ∀ s ∈ Set.uIcc 0 τ.im, HasDerivWithinAt g (p ⟨τ.re, s⟩ - p 0) (Set.uIcc 0 τ.im) s := by
    intro s hs
    have h1 := (hball _ (hmem s hs)).1
    have h2 : HasDerivAt (fun s => s • p 0) (p 0) s := by
      simpa using (hasDerivAt_id s).smul_const (p 0)
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.uIcc 0 τ.im, ‖p ⟨τ.re, s⟩ - p 0‖ ≤ c / 2 := fun s hs => (hball _ (hmem s hs)).2
  have hmv := (convex_uIcc 0 τ.im).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  have e1 : g τ.im - g 0 = F τ - F (τ.re : ℂ) - τ.im • p 0 := by
    simp only [hg, zero_smul, sub_zero]
    have : (⟨τ.re, 0⟩ : ℂ) = (τ.re : ℂ) := Complex.ext (by simp) (by simp)
    rw [this]
    abel
  rw [e1, sub_zero, Real.norm_eq_abs] at hmv
  have hre : ‖τ.re‖ ≤ ‖τ‖ := by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm τ
  have him : |τ.im| ≤ ‖τ‖ := Complex.abs_im_le_norm τ
  have eval : (Complex.reCLM.smulRight q + Complex.imCLM.smulRight (p 0)) τ = τ.re • q + τ.im • p 0 := by
    simp
  rw [eval]
  calc ‖F τ - F 0 - (τ.re • q + τ.im • p 0)‖
      = ‖(F τ - F (τ.re : ℂ) - τ.im • p 0) + (F (τ.re : ℂ) - F 0 - τ.re • q)‖ := by
        congr 1; abel
    _ ≤ ‖F τ - F (τ.re : ℂ) - τ.im • p 0‖ + ‖F (τ.re : ℂ) - F 0 - τ.re • q‖ := norm_add_le _ _
    _ ≤ c / 2 * |τ.im| + c / 2 * ‖τ.re‖ := add_le_add hmv hτ1
    _ ≤ c / 2 * ‖τ‖ + c / 2 * ‖τ‖ := by gcongr
    _ = c * ‖τ‖ := by ring

/-- A real derivative which is multiplication by `c` is the complex derivative `c`. -/
theorem hasDerivAt_of_hasFDerivAt_real {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {c x : ℂ} (h : HasFDerivAt F L x)
    (hL : ∀ τ, L τ = τ * c) : HasDerivAt F c x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have := hasFDerivAt_iff_isLittleO_nhds_zero.1 h
  simpa [hL, smul_eq_mul] using this

/-- A strict real derivative which is multiplication by `c` is the strict complex derivative `c`. -/
theorem hasStrictDerivAt_of_hasStrictFDerivAt_real {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {c x : ℂ}
    (h : HasStrictFDerivAt F L x) (hL : ∀ τ, L τ = τ * c) : HasStrictDerivAt F c x := by
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt, hasStrictFDerivAt_iff_isLittleO]
  have := hasStrictFDerivAt_iff_isLittleO.1 h
  simpa [hL, smul_eq_mul] using this

/-- The real linear map `τ ↦ Re τ • α + Im τ • β` is multiplication by `α` when `β = i α`. -/
theorem reim_eq_mul {α β : ℂ} (h : α + Complex.I * β = 0) (τ : ℂ) :
    (Complex.reCLM.smulRight α + Complex.imCLM.smulRight β) τ = τ * α := by
  have hβ : β = Complex.I * α := by
    have : Complex.I * (α + Complex.I * β) = 0 := by rw [h, mul_zero]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -this + β * hI
  show Complex.reCLM τ • α + Complex.imCLM τ • β = τ * α
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul, hβ]
  conv_rhs => rw [← Complex.re_add_im τ]
  ring

/-- **Composition with a local inverse.** If `h (z τ) = F τ` for all `τ`, `z` has a non-zero strict complex
derivative `z'` at `0` and `F` has complex derivative `F'` at `0`, then `h` has complex derivative `F' z'⁻¹` at
`z 0`. -/
theorem hasDerivAt_of_comp {h z F : ℂ → ℂ} {z' F' : ℂ} (hz : HasStrictDerivAt z z' 0) (hz0 : z' ≠ 0)
    (hF : HasDerivAt F F' 0) (hc : ∀ τ, h (z τ) = F τ) : HasDerivAt h (F' * z'⁻¹) (z 0) := by
  have hL := hz.to_localInverse hz0
  have hL0 : hz.localInverse z z' 0 hz0 (z 0) = 0 :=
    (hz.hasStrictFDerivAt_equiv hz0).localInverse_apply_image
  have hR := hz.eventually_right_inverse hz0
  have hF' : HasDerivAt F F' (hz.localInverse z z' 0 hz0 (z 0)) := by rw [hL0]; exact hF
  have hcomp := hF'.comp (z 0) hL.hasDerivAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hR] with y hy
  show h y = F (hz.localInverse z z' 0 hz0 y)
  rw [← hc, hy]

/-- **The identity theorem on the unit disk**: a function complex differentiable on the disk which vanishes near
some point of the disk vanishes on the disk. -/
theorem eq_zero_of_differentiable_ball {h : ℂ → ℂ} (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ h z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (h0 : h =ᶠ[𝓝 z₀] 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, h z = 0 := by
  have han : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) 1) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hd z hz).differentiableWithinAt) Metric.isOpen_ball
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected hz₀ h0 hz

end TheoryLayer.Proofs.Examples.Regularity
