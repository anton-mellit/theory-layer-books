import Mathlib

/-!
# Analysis of one-parameter groups of matrices (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.LieAlgebra`. It uses only Mathlib. Complex matrices
`Matrix I I ℂ` carry the operator norm (`Matrix.Norms.Operator`, scoped), which makes them a complete normed algebra;
its topology is the product topology, so that derivatives of curves of matrices do not depend on the choice between
this norm and the entrywise norm of `I → I → ℂ` (`hasDerivAt_pi_iff`).

* `hasDerivAt_iff_eps`: the derivative of a curve of matrices at `0` in terms of `ε` and `δ`, entry by entry;
* `expCurve`: the curve `t ↦ exp(t X)`, a one-parameter group with derivative `X` at `0`;
* `eq_expCurve`: a one-parameter group with derivative `X` at `0` is `t ↦ exp(t X)`;
* `exists_hasDerivAt_of_continuous`: a continuous one-parameter group of matrices is differentiable at `0`;
* `unitary_expCurve_iff`: `exp(t X)` is unitary for every `t` if and only if `X* = −X`.
-/

namespace TheoryLayer.Proofs.LieAlgebra

open scoped _root_.Topology Matrix.Norms.Operator
open Filter

section

variable {I : Type}

/-- The derivative of a curve of matrices is the same for the entrywise norm of `I → I → ℂ` and for the operator
norm of `Matrix I I ℂ`: both norms give the product topology. -/
theorem hasDerivAt_pi_iff (c : ℝ → I → I → ℂ) (D : I → I → ℂ) (x : ℝ) :
    HasDerivAt c D x ↔ HasDerivAt (fun y => Matrix.of (c y)) (Matrix.of D) x :=
  Iff.rfl

/-- The same as `hasDerivAt_pi_iff`, for a curve of matrices. -/
theorem hasDerivAt_matrix_iff (c : ℝ → Matrix I I ℂ) (D : Matrix I I ℂ) (x : ℝ) :
    HasDerivAt c D x ↔ HasDerivAt (F := I → I → ℂ) (fun y => (c y : I → I → ℂ)) (D : I → I → ℂ) x :=
  Iff.rfl

end

/-- **The derivative at `0` of a curve of matrices, with `ε` and `δ`**, entry by entry, in the form of the book. -/
theorem hasDerivAt_iff_eps {I : Type} [Finite I] (F : ℝ → I → I → ℂ) (D : I → I → ℂ) :
    HasDerivAt F D 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x * x < δ → ∀ a b,
      Complex.normSq (F x a b - F 0 a b - (x : ℂ) * D a b) ≤ ε * (x * x) := by
  have := Fintype.ofFinite I
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [sub_zero]
  have hentry : ∀ (x : ℝ) a b, (F x - F 0 - x • D) a b = F x a b - F 0 a b - (x : ℂ) * D a b := by
    intro x a b
    simp [Complex.real_smul]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (h (Real.sqrt_pos.2 hε))
    refine ⟨δ * δ, mul_pos hδ hδ, fun x hx a b => ?_⟩
    have hx' : dist x 0 < δ := by
      rw [Real.dist_0_eq_abs]
      have : |x| * |x| < δ * δ := by rw [abs_mul_abs_self]; exact hx
      nlinarith [abs_nonneg x]
    have h1 := hδ' hx'
    have h2 : ‖F x a b - F 0 a b - (x : ℂ) * D a b‖ ≤ Real.sqrt ε * |x| := by
      rw [← hentry, ← Real.norm_eq_abs]
      exact ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ a)).trans h1
    rw [Complex.normSq_eq_norm_sq]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs] at h3
    nlinarith
  · intro h c hc
    obtain ⟨δ, hδ, hδ'⟩ := h (c * c) (mul_pos hc hc)
    refine Metric.eventually_nhds_iff.2 ⟨Real.sqrt δ, Real.sqrt_pos.2 hδ, fun x hx => ?_⟩
    rw [Real.dist_0_eq_abs] at hx
    have hxx : x * x < δ := by
      have := Real.lt_sqrt (abs_nonneg x) |>.1 hx
      rwa [sq_abs, sq] at this
    have hcx : 0 ≤ c * ‖x‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg hcx).2 fun a => (pi_norm_le_iff_of_nonneg hcx).2 fun b => ?_
    rw [hentry]
    have h1 := hδ' x hxx a b
    rw [Complex.normSq_eq_norm_sq] at h1
    rw [Real.norm_eq_abs]
    have h2 : (c * |x|) ^ 2 = c * c * (x * x) := by rw [mul_pow, sq_abs]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans h2.ge)

section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **The curve `t ↦ exp(t X)`** of complex matrices. -/
noncomputable def expCurve (X : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ := NormedSpace.exp (t • X)

theorem expCurve_zero (X : Matrix I I ℂ) : expCurve X 0 = 1 := by
  simp [expCurve]

theorem expCurve_add (X : Matrix I I ℂ) (s t : ℝ) : expCurve X (s + t) = expCurve X s * expCurve X t := by
  unfold expCurve
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)

theorem hasDerivAt_expCurve (X : Matrix I I ℂ) (t : ℝ) : HasDerivAt (expCurve X) (expCurve X t * X) t :=
  hasDerivAt_exp_smul_const X t

theorem hasDerivAt_expCurve_zero (X : Matrix I I ℂ) : HasDerivAt (expCurve X) X 0 := by
  simpa [expCurve_zero] using hasDerivAt_expCurve X 0

theorem continuous_expCurve (X : Matrix I I ℂ) : Continuous (expCurve X) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_expCurve X t).continuousAt

theorem expCurve_mul_neg (X : Matrix I I ℂ) (t : ℝ) : expCurve X t * expCurve (-X) t = 1 := by
  unfold expCurve
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl X).neg_right.smul_left t).smul_right t), smul_neg,
    add_neg_cancel, NormedSpace.exp_zero]

/-- **A one-parameter group of matrices with derivative `X` at `0` is `t ↦ exp(t X)`.** -/
theorem eq_expCurve {c : ℝ → Matrix I I ℂ} {X : Matrix I I ℂ} (h0 : c 0 = 1)
    (hadd : ∀ s t, c (s + t) = c s * c t) (hd : HasDerivAt c X 0) : c = expCurve X := by
  have hder : ∀ t, HasDerivAt c (c t * X) t := by
    intro t
    have h1 : HasDerivAt (fun h => c t * c h) (c t * X) (t - t) := by
      rw [sub_self]; exact hd.const_mul (c t)
    have h2 := h1.comp_sub_const t t
    have he : (fun y => c t * c (y - t)) = c := by
      funext y
      rw [← hadd, add_sub_cancel]
    rw [he] at h2
    exact h2
  have hcomm : ∀ t, c t * X = X * c t := by
    intro t
    have e1 : HasDerivAt (fun h => c h * c t) (X * c t) 0 := by exact hd.mul_const (c t)
    have e2 : HasDerivAt (fun h => c h * c t) (c t * X) 0 := by
      have : (fun h => c h * c t) = fun h => c t * c h := funext fun h => by rw [← hadd, ← hadd, add_comm]
      rw [this]
      exact hd.const_mul (c t)
    exact e2.unique e1
  have hψ : ∀ t, HasDerivAt (fun y => expCurve (-X) y * c y) 0 t := by
    intro t
    have := (hasDerivAt_expCurve (-X) t).mul (hder t)
    refine this.congr_deriv ?_
    rw [hcomm t]
    noncomm_ring
  have hconst : ∀ t, expCurve (-X) t * c t = 1 := by
    intro t
    have := is_const_of_deriv_eq_zero (fun y => (hψ y).differentiableAt) (fun y => (hψ y).deriv) t 0
    rw [this, expCurve_zero, h0, one_mul]
  funext t
  calc c t = expCurve X t * expCurve (-X) t * c t := by rw [expCurve_mul_neg, one_mul]
    _ = expCurve X t := by rw [mul_assoc, hconst, mul_one]

/-- **A continuous one-parameter group of matrices is differentiable at `0`.** With `G(u) = ∫₀ᵘ c`, the matrix
`M = ε⁻¹ G(ε)` is invertible for some `ε ≠ 0` (it tends to `c(0) = 1` as `ε → 0`), and `c(t) M = ε⁻¹ (G(t + ε) − G(t))`
is differentiable in `t`. -/
theorem exists_hasDerivAt_of_continuous {c : ℝ → Matrix I I ℂ} (hc : Continuous c) (h0 : c 0 = 1)
    (hadd : ∀ s t, c (s + t) = c s * c t) : ∃ D, HasDerivAt c D 0 := by
  set G : ℝ → Matrix I I ℂ := fun u => ∫ s in (0 : ℝ)..u, c s with hGdef
  have hG : ∀ u, HasDerivAt G (c u) u := fun u => (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hslope : Tendsto (fun u : ℝ => u⁻¹ • G u) (𝓝[≠] 0) (𝓝 1) := by
    have := hasDerivAt_iff_tendsto_slope.1 (hG 0)
    rw [h0] at this
    refine this.congr fun u => ?_
    simp [slope_def_module, G]
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsUnit (u⁻¹ • G u) :=
    hslope (Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨ε, hε⟩ := hev.exists
  obtain ⟨Mu, hMu⟩ := hε
  have key : ∀ t, c t * (ε⁻¹ • G ε) = ε⁻¹ • (G (t + ε) - G t) := by
    intro t
    rw [mul_smul_comm]
    congr 1
    have h1 : c t * G ε = ∫ s in (0 : ℝ)..ε, c t * c s := by
      have := (ContinuousLinearMap.mul ℝ (Matrix I I ℂ) (c t)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 ε)
      simpa using this.symm
    rw [h1]
    simp_rw [← hadd]
    rw [intervalIntegral.integral_comp_add_left (fun s => c s) t, add_zero, hGdef,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (t + ε)) (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)]
  have hc' : c = fun t => (ε⁻¹ • (G (t + ε) - G t)) * ((Mu⁻¹ : (Matrix I I ℂ)ˣ) : Matrix I I ℂ) := by
    funext t
    rw [← key, ← hMu, mul_assoc, Units.mul_inv, mul_one]
  have h1 : HasDerivAt (fun t => G (t + ε)) (c (0 + ε)) 0 := (hG (0 + ε)).comp_add_const 0 ε
  have h2 := ((h1.sub (hG 0)).const_smul ε⁻¹).mul_const ((Mu⁻¹ : (Matrix I I ℂ)ˣ) : Matrix I I ℂ)
  exact ⟨_, h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => congrFun hc' t)⟩

theorem star_expCurve (X : Matrix I I ℂ) (t : ℝ) : star (expCurve X t) = expCurve (star X) t := by
  unfold expCurve
  rw [NormedSpace.star_exp, star_smul, star_trivial]

/-- **`exp(t X)` is unitary for every `t` if and only if `X* = −X`.** -/
theorem unitary_expCurve_iff (X : Matrix I I ℂ) :
    (∀ t, star (expCurve X t) * expCurve X t = 1) ↔ star X = -X := by
  constructor
  · intro h
    have hinv : ∀ t, star (expCurve X t) = expCurve (-X) t := by
      intro t
      calc star (expCurve X t) = star (expCurve X t) * (expCurve X t * expCurve (-X) t) := by
            rw [expCurve_mul_neg, mul_one]
        _ = expCurve (-X) t := by rw [← mul_assoc, h, one_mul]
    have he : expCurve (star X) = expCurve (-X) := funext fun t => by rw [← star_expCurve, hinv]
    have h1 := hasDerivAt_expCurve_zero (star X)
    rw [he] at h1
    exact h1.unique (hasDerivAt_expCurve_zero (-X))
  · intro h t
    rw [star_expCurve, h]
    have := expCurve_mul_neg (-X) t
    rwa [neg_neg] at this

end

end TheoryLayer.Proofs.LieAlgebra
