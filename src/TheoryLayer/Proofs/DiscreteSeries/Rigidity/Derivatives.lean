import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Bump

/-!
# Right derivatives of weighted smears (compact edition)

Untrusted proof code. A helper of `TheoryLayer.Proofs.DiscreteSeries.Rigidity`; it uses only Mathlib and the
imported compact edition. On `G = U(diag ε)` with Lie algebra `𝔤 = 𝔲(diag ε)` (`unitaryLie`):

* **Complexified right derivatives in coordinates** (`HasRD ψ D`): the functions `D a b` are continuous, and for
  every `Y ∈ 𝔤` and `g`, the curve `t ↦ ψ(g exp(t Y))` has derivative `Σ_ab Y_ab D_ab(g)` at `t = 0`. So `D a b` is
  the complexified right derivative `R_{E_ab} ψ`, and `R_Y ψ = Σ Y_ab R_{E_ab} ψ` is linear in the direction.
  Then the derivative at every time `t` is `Σ Y_ab D_ab(g exp(t Y))` (`HasRD.hasDerivAt`), and along the curve
  `t ↦ g exp(t Y) y` it is `Σ (y⁻¹ Y y)_cd D_cd(g exp(t Y) y)`, because `y⁻¹ exp(t Y) y = exp(t y⁻¹ Y y)` and
  `y⁻¹ Y y ∈ 𝔤` (`adInv`, `conj_expU`, `HasRD.hasDerivAt_conj`).
* **Weighted smears** `S_w ψ(g) = ∫ w(y) ψ(g y) dy` (`wsmear`), for a continuous weight `w` with compact support.
  Differentiating under the integral sign (`hasDerivAt_integral_weight`, dominated by a constant times `|w|`):
  `R_Y S_w ψ(g) = ∫ w(y) Σ (y⁻¹ Y y)_cd D_cd(g y) dy = Σ_ab Y_ab Σ_cd S_{w_abcd} D_cd(g)` with the weights
  `w_abcd(y) = w(y) (y⁻¹)_ca y_bd` (`tw`). So `HasRD (S_w ψ) (fun a b ↦ Σ_cd S_{w_abcd} D_cd)` (`HasRD.wsmear`).
* Finite sums and constant multiples (`HasRD.sum`, `HasRD.const_mul`).
-/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-! ## One-parameter subgroups and conjugation -/

theorem expU_add (Y : unitaryLie (signMatrix ε)) (s t : ℝ) :
    (expU ((s + t) • Y) : USign ε) = expU (s • Y) * expU (t • Y) := by
  apply Subtype.ext; apply Units.ext
  simp only [val_expU_coe, Subgroup.coe_mul, Units.val_mul, add_smul, Submodule.coe_add, Submodule.coe_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl Y.1).smul_left s).smul_right t)

theorem coe_inv_USign (y : USign ε) : ((y⁻¹ : USign ε) : Matrix n n ℂ) = ((y : Matrix n n ℂ))⁻¹ := by
  simp

/-- `Ad(y⁻¹) Y = y⁻¹ Y y`, in the Lie algebra. -/
def adInv (y : USign ε) (Y : unitaryLie (signMatrix ε)) : unitaryLie (signMatrix ε) :=
  ⟨((y⁻¹ : USign ε) : Matrix n n ℂ) * Y.1 * (y : Matrix n n ℂ), by
    have hI : IsHermInvolution (signMatrix ε) := inferInstance
    have hJ : (signMatrix ε)ᴴ = signMatrix ε := hI.isHermitian.eq
    have hJJ : signMatrix ε * signMatrix ε = 1 := hI.mul_self
    have hJJ' : ∀ X : Matrix n n ℂ, signMatrix ε * (signMatrix ε * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    have hY : Y.1ᴴ * signMatrix ε + signMatrix ε * Y.1 = 0 := Y.2
    show (((y⁻¹ : USign ε) : Matrix n n ℂ) * Y.1 * (y : Matrix n n ℂ))ᴴ * signMatrix ε +
      signMatrix ε * (((y⁻¹ : USign ε) : Matrix n n ℂ) * Y.1 * (y : Matrix n n ℂ)) = 0
    rw [coe_inv_USign, U.inv_mat]
    have e : (signMatrix ε * (y : Matrix n n ℂ)ᴴ * signMatrix ε * Y.1 * (y : Matrix n n ℂ))ᴴ * signMatrix ε +
        signMatrix ε * (signMatrix ε * (y : Matrix n n ℂ)ᴴ * signMatrix ε * Y.1 * (y : Matrix n n ℂ)) =
        (y : Matrix n n ℂ)ᴴ * ((Y.1ᴴ * signMatrix ε + signMatrix ε * Y.1) * (y : Matrix n n ℂ)) := by
      simp only [Matrix.conjTranspose_mul, hJ, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        Matrix.add_mul, Matrix.mul_add, hJJ', hJJ, Matrix.mul_one]
    rw [e, hY, Matrix.zero_mul, Matrix.mul_zero]⟩

theorem adInv_apply (y : USign ε) (Y : unitaryLie (signMatrix ε)) (c d : n) :
    (adInv y Y).1 c d = ∑ a, ∑ b, Y.1 a b * (((y⁻¹ : USign ε) : Matrix n n ℂ) c a * (y : Matrix n n ℂ) b d) := by
  simp only [adInv, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `y⁻¹ exp(t Y) y = exp(t y⁻¹ Y y)`. -/
theorem conj_expU (y : USign ε) (Y : unitaryLie (signMatrix ε)) (t : ℝ) :
    y⁻¹ * expU (t • Y) * y = expU (t • adInv y Y) := by
  apply Subtype.ext; apply Units.ext
  have hu : IsUnit ((y⁻¹ : USign ε) : Matrix n n ℂ) := (y⁻¹ : USign ε).1.isUnit
  have hinv : (((y⁻¹ : USign ε) : Matrix n n ℂ))⁻¹ = (y : Matrix n n ℂ) := by
    rw [coe_inv_USign, Matrix.nonsing_inv_nonsing_inv _ ((y : USign ε).1.isUnit.map Matrix.detMonoidHom)]
  simp only [val_expU_coe, Subgroup.coe_mul, Units.val_mul, Submodule.coe_smul]
  rw [show t • (adInv y Y).1 = ((y⁻¹ : USign ε) : Matrix n n ℂ) * (t • Y.1) *
      (((y⁻¹ : USign ε) : Matrix n n ℂ))⁻¹ by
    rw [hinv, adInv]
    simp only [Matrix.mul_smul, Matrix.smul_mul], Matrix.exp_conj _ _ hu, hinv]

/-! ## Complexified right derivatives in coordinates -/

/-- **`D a b` are the complexified right derivatives `R_{E_ab} ψ`**: they are continuous, and for every `Y` in the
Lie algebra the curve `t ↦ ψ(g exp(t Y))` has derivative `Σ Y_ab D_ab(g)` at `0`. -/
def HasRD (ψ : USign ε → ℂ) (D : n → n → USign ε → ℂ) : Prop :=
  (∀ a b, Continuous (D a b)) ∧ ∀ (Y : unitaryLie (signMatrix ε)) (g : USign ε),
    HasDerivAt (fun t : ℝ => ψ (g * expU (t • Y))) (∑ a, ∑ b, Y.1 a b * D a b g) 0

variable {ψ : USign ε → ℂ} {D : n → n → USign ε → ℂ}

/-- The derivative at every time. -/
theorem HasRD.hasDerivAt (h : HasRD ψ D) (g : USign ε) (Y : unitaryLie (signMatrix ε)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (g * expU (s • Y))) (∑ a, ∑ b, Y.1 a b * D a b (g * expU (t • Y))) t := by
  have h1 : HasDerivAt (fun s : ℝ => ψ (g * expU (t • Y) * expU (s • Y)))
      (∑ a, ∑ b, Y.1 a b * D a b (g * expU (t • Y))) (t - t) := by
    rw [sub_self]
    exact h.2 Y _
  refine (h1.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only
  rw [mul_assoc, ← expU_add, add_sub_cancel]

/-- The derivative along `t ↦ g exp(t Y) y`. -/
theorem HasRD.hasDerivAt_conj (h : HasRD ψ D) (g y : USign ε) (Y : unitaryLie (signMatrix ε)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (g * expU (s • Y) * y))
      (∑ c, ∑ d, (adInv y Y).1 c d * D c d (g * expU (t • Y) * y)) t := by
  have h1 := h.hasDerivAt (g * y) (adInv y Y) t
  have e : ∀ s : ℝ, g * expU (s • Y) * y = g * y * expU (s • adInv y Y) := fun s => by
    rw [← conj_expU]
    group
  simp only [e]
  exact h1

/-! ## Differentiation under the integral sign -/

/-- **Differentiation under the integral sign**, for a continuous weight with compact support. -/
theorem hasDerivAt_integral_weight {w : USign ε → ℂ} (hw : Continuous w) (hws : HasCompactSupport w)
    {Ψ Ψ' : ℝ → USign ε → ℂ} (hΨ : ∀ t, Continuous (Ψ t)) (hΨ' : Continuous (Function.uncurry Ψ'))
    (hd : ∀ y t, HasDerivAt (fun s => Ψ s y) (Ψ' t y) t) :
    HasDerivAt (fun t => ∫ y, w y * Ψ t y) (∫ y, w y * Ψ' 0 y) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hws.isCompact |>.exists_bound_of_continuousOn
    hΨ'.continuousOn
  have hwi : Integrable w volume := hw.integrable_of_hasCompactSupport hws
  have hb : ∀ y, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖w y * Ψ' t y‖ ≤ ‖w y‖ * C := by
    intro y t ht
    rw [norm_mul]
    by_cases hy : w y = 0
    · simp [hy]
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      exact hC (t, y) ⟨ht', subset_tsupport w hy⟩
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun t y => w y * Ψ t y)
    (F' := fun t y => w y * Ψ' t y) (x₀ := 0) (bound := fun y => ‖w y‖ * C) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hw.mul (hΨ t)).aestronglyMeasurable)
    ((hw.mul (hΨ 0)).integrable_of_hasCompactSupport hws.mul_right)
    ((hw.mul (hΨ'.comp (Continuous.prodMk_right 0))).aestronglyMeasurable)
    (Eventually.of_forall fun y t ht => hb y t ht) (hwi.norm.mul_const C)
    (Eventually.of_forall fun y t _ => (hd y t).const_mul (w y))
  exact this.2

/-! ## Weighted smears -/

/-- **The weighted smear** `S_w ψ(g) = ∫ w(y) ψ(g y) dy`. -/
def wsmear (w ψ : USign ε → ℂ) (g : USign ε) : ℂ := ∫ y, w y * ψ (g * y)

/-- The weights `w_abcd(y) = w(y) (y⁻¹)_ca y_bd`. -/
def tw (w : USign ε → ℂ) (a b c d : n) (y : USign ε) : ℂ :=
  w y * (((y⁻¹ : USign ε) : Matrix n n ℂ) c a * (y : Matrix n n ℂ) b d)

theorem continuous_mat_apply (c d : n) : Continuous fun y : USign ε => (y : Matrix n n ℂ) c d :=
  (continuous_apply d).comp ((continuous_apply c).comp U.continuous_mat)

theorem continuous_tw {w : USign ε → ℂ} (hw : Continuous w) (a b c d : n) : Continuous (tw w a b c d) :=
  hw.mul (((continuous_mat_apply c a).comp continuous_inv).mul (continuous_mat_apply b d))

theorem hasCompactSupport_tw {w : USign ε → ℂ} (hws : HasCompactSupport w) (a b c d : n) :
    HasCompactSupport (tw w a b c d) :=
  hws.mul_right

theorem continuous_wsmear {w : USign ε → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) (hψ : Continuous ψ) :
    Continuous (wsmear w ψ) := by
  have e : wsmear w ψ = fun g => ∫ y in tsupport w, w y * ψ (g * y) := by
    funext g
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  rw [e]
  exact continuous_parametric_integral_of_continuous
    (f := fun g y => w y * ψ (g * y)) ((hw.comp continuous_snd).mul (hψ.comp continuous_mul)) hws.isCompact

theorem integrable_wsmear {w : USign ε → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) (hψ : Continuous ψ)
    (g : USign ε) : Integrable (fun y => w y * ψ (g * y)) volume :=
  (hw.mul (hψ.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hws.mul_right

theorem sum4_comm {β : Type*} [AddCommMonoid β] (F : n → n → n → n → β) :
    ∑ c, ∑ d, ∑ a, ∑ b, F c d a b = ∑ a, ∑ b, ∑ c, ∑ d, F c d a b :=
  calc ∑ c, ∑ d, ∑ a, ∑ b, F c d a b = ∑ c, ∑ a, ∑ d, ∑ b, F c d a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F c d a b := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ d, F c d a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, F c d a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem integral_sum4 (Yf : n → n → ℂ) (F : n → n → n → n → USign ε → ℂ)
    (hF : ∀ a b c d, Integrable (F a b c d) volume) :
    ∫ y, ∑ a, ∑ b, Yf a b * ∑ c, ∑ d, F a b c d y = ∑ a, ∑ b, Yf a b * ∑ c, ∑ d, ∫ y, F a b c d y := by
  have h2 : ∀ a b, Integrable (fun y => ∑ c, ∑ d, F a b c d y) volume := fun a b =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hF a b c d
  refine (integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (h2 a b).const_mul _).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  refine (integral_finsetSum _ fun b _ => (h2 a b).const_mul _).trans (Finset.sum_congr rfl fun b _ => ?_)
  refine (integral_const_mul _ _).trans (congrArg _ ?_)
  refine (integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hF a b c d).trans
    (Finset.sum_congr rfl fun c _ => ?_)
  exact integral_finsetSum _ fun d _ => hF a b c d

/-- **The right derivatives of a weighted smear**: `R_{E_ab} S_w ψ = Σ_cd S_{w_abcd} R_{E_cd} ψ`. -/
theorem HasRD.wsmear (h : HasRD ψ D) (hψ : Continuous ψ) {w : USign ε → ℂ} (hw : Continuous w)
    (hws : HasCompactSupport w) :
    HasRD (wsmear w ψ) (fun a b g => ∑ c, ∑ d, wsmear (tw w a b c d) (D c d) g) := by
  refine ⟨fun a b => continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
    continuous_wsmear (continuous_tw hw a b c d) (hasCompactSupport_tw hws a b c d) (h.1 c d), fun Y g => ?_⟩
  have hd := hasDerivAt_integral_weight hw hws (Ψ := fun t y => ψ (g * expU (t • Y) * y))
    (Ψ' := fun t y => ∑ c, ∑ d, (adInv y Y).1 c d * D c d (g * expU (t • Y) * y))
    (fun t => hψ.comp (continuous_const.mul continuous_id))
    (by
      refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => ?_
      have hY : Continuous fun y : USign ε => (adInv y Y).1 c d := by
        simp only [adInv_apply]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_const.mul
          (((continuous_mat_apply c a).comp continuous_inv).mul (continuous_mat_apply b d))
      refine (hY.comp continuous_snd).mul ((h.1 c d).comp ?_)
      exact (continuous_const.mul ((continuous_expU.comp (continuous_fst.smul continuous_const)))).mul
        continuous_snd)
    (fun y t => h.hasDerivAt_conj g y Y t)
  simp only [zero_smul, expU_zero, mul_one] at hd
  refine hd.congr_deriv ?_
  -- the derivative in coordinates
  have hint : ∀ a b c d, Integrable (fun y => tw w a b c d y * D c d (g * y)) volume := fun a b c d =>
    integrable_wsmear (continuous_tw hw a b c d) (hasCompactSupport_tw hws a b c d) (h.1 c d) g
  have e1 : ∀ y : USign ε, w y * ∑ c, ∑ d, (adInv y Y).1 c d * D c d (g * y) =
      ∑ a, ∑ b, Y.1 a b * ∑ c, ∑ d, tw w a b c d y * D c d (g * y) := by
    intro y
    calc w y * ∑ c, ∑ d, (adInv y Y).1 c d * D c d (g * y)
        = ∑ c, ∑ d, ∑ a, ∑ b, Y.1 a b * (tw w a b c d y * D c d (g * y)) := by
          simp only [adInv_apply, tw, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = ∑ a, ∑ b, ∑ c, ∑ d, Y.1 a b * (tw w a b c d y * D c d (g * y)) := sum4_comm _
      _ = ∑ a, ∑ b, Y.1 a b * ∑ c, ∑ d, tw w a b c d y * D c d (g * y) := by simp only [Finset.mul_sum]
  simp only [e1]
  exact integral_sum4 (fun a b => Y.1 a b) _ hint

/-- **Finite sums.** -/
theorem HasRD.sum {ι : Type*} (s : Finset ι) {f : ι → USign ε → ℂ} {D' : ι → n → n → USign ε → ℂ}
    (h : ∀ i ∈ s, HasRD (f i) (D' i)) :
    HasRD (fun g => ∑ i ∈ s, f i g) (fun a b g => ∑ i ∈ s, D' i a b g) := by
  refine ⟨fun a b => continuous_finsetSum _ fun i hi => (h i hi).1 a b, fun Y g => ?_⟩
  have := HasDerivAt.fun_sum (u := s) (fun i hi => (h i hi).2 Y g)
  refine this.congr_deriv ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- **Constant multiples.** -/
theorem HasRD.const_mul (h : HasRD ψ D) (c : ℂ) : HasRD (fun g => c * ψ g) (fun a b g => c * D a b g) := by
  refine ⟨fun a b => continuous_const.mul (h.1 a b), fun Y g => ?_⟩
  refine ((h.2 Y g).const_mul c).congr_deriv ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
