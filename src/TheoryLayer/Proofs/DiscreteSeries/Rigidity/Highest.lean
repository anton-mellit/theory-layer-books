import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Derivatives

/-!
# `K`-highest vectors and the Casimir eigenvalue pass to smears (compact edition)

Untrusted proof code. A helper of `TheoryLayer.Proofs.DiscreteSeries.Rigidity`; it uses only Mathlib and the
imported compact edition. Let `φ` be continuous on `G = U(diag ε)` with complexified right derivatives
`D a b = R_{E_ab} φ` in the sense of `HasRD`, and `α` a bump; `smear φ α = S_α̌ φ` with `α̌(y) = α(y⁻¹)`.

* **Derivatives of bumps are derivatives of smears** (`smear_bumpDeriv`): if `HasRD (smear φ α) V`, then
  `smear φ (X α) = Σ X_ab V_ab` for every complex matrix `X` (`hasDerivAt_smear` for `X` in the Lie algebra, and
  `X = Y₁ + i Y₂` with `Y₁`, `Y₂` in the Lie algebra, `eq_unitaryLiePart_add_I_smul`).
* **Compact directions** (`hasDerivAt_wsmear_k`). If the weight `w` is invariant under conjugation by `K` and `Y` is
  block diagonal, then `exp(t Y) ∈ K` and `S_w φ(g k) = ∫ w(y) φ(g y k) dy` (substitute `y ↦ k y k⁻¹`), so
  `R_Y S_w φ = Σ Y_ab S_w D_ab`: no twist by `Ad(y)`.
* **`K`-highest** (`smear_E_eq`): for `α` invariant under conjugation by `K` and `ε_a = ε_b`, `D_ab = c φ` gives
  `smear φ (E_ab α) = c smear φ α`.
* **The Casimir operator** (`smear_casimir`): if moreover `D_cd` has the right derivatives `D2 a b c d`, then
  `smear φ (Σ_ab E_ab E_ba α) = ∫ α̌(y) Σ_{abcdef} (y⁻¹)_cb y_ad (y⁻¹)_ea y_bf D2 e f c d(g y) dy`, and the sum over
  `a`, `b` contracts to `δ_ed δ_cf` (`casimir_contract`, the invariance of `Σ E_ab ⊗ E_ba` under conjugation): the
  smear of `Σ_ab D2 a b b a = c φ` is `c smear φ α`.
-/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

set_option linter.unusedSectionVars false

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-! ## Block diagonal directions -/

/-- `Y` is block diagonal: `Y_ij = 0` when `ε_i ≠ ε_j`. -/
def IsBlockDiagS (ε : n → ℤˣ) (Y : Matrix n n ℂ) : Prop := ∀ i j, ε i ≠ ε j → Y i j = 0

theorem expU_mem_maxCompactU {Y : unitaryLie (signMatrix ε)} (hY : IsBlockDiagS ε Y.1) (t : ℝ) :
    (expU (t • Y) : USign ε) ∈ maxCompactU ε := by
  refine mem_maxCompactU.2 (mem_blockDiagAlg_iff_commute.2 ?_)
  have h : Commute (signMatrix ε) Y.1 := mem_blockDiagAlg_iff_commute.1 (mem_blockDiagAlg.2 hY)
  simp only [val_expU_coe, Submodule.coe_smul]
  exact (h.smul_right t).exp_right

theorem isBlockDiagS_unitaryLiePart {X : Matrix n n ℂ} (hX : IsBlockDiagS ε X) :
    IsBlockDiagS ε (unitaryLiePart ε X).1 := by
  intro i j h
  have h1 := hX i j h
  have h2 := hX j i (Ne.symm h)
  simp [unitaryLiePart, signMatrix, Matrix.inv_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, h1, h2]

theorem isBlockDiagS_smul {X : Matrix n n ℂ} (hX : IsBlockDiagS ε X) (c : ℂ) : IsBlockDiagS ε (c • X) :=
  fun i j h => by simp [hX i j h]

theorem isBlockDiagS_single {a b : n} (hab : ε a = ε b) :
    IsBlockDiagS ε (Matrix.single a b (1 : ℂ)) := by
  intro i j h
  rw [Matrix.single_apply]
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'
    exact absurd hab h
  · rfl

theorem sum_single (a b : n) (F : n → n → ℂ) :
    ∑ c, ∑ d, (Matrix.single a b (1 : ℂ)) c d * F c d = F a b := by
  simp [Matrix.single_apply, ite_and]

/-- `Σ X_ab U_ab = Σ (Y₁)_ab U_ab + i Σ (Y₂)_ab U_ab` for `X = Y₁ + i Y₂`, `Y₁`, `Y₂` in the Lie algebra. -/
theorem sum_unitaryLiePart (ε : n → ℤˣ) (X : Matrix n n ℂ) (U : n → n → ℂ) :
    ∑ a, ∑ b, X a b * U a b = ∑ a, ∑ b, (unitaryLiePart ε X).1 a b * U a b +
      Complex.I * ∑ a, ∑ b, (unitaryLiePart ε (-Complex.I • X)).1 a b * U a b := by
  conv_lhs => rw [eq_unitaryLiePart_add_I_smul ε X]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- A complex identity from the real directions: if `Σ Y_ab V_ab = Σ Y_ab W_ab` for all `Y` in the Lie algebra with
the property `P`, then `Σ X_ab V_ab = Σ X_ab W_ab` for every complex `X` whose two parts have the property `P`. -/
theorem sum_eq_of_real {P : Matrix n n ℂ → Prop} {V W : n → n → ℂ}
    (h : ∀ Y : unitaryLie (signMatrix ε), P Y.1 → ∑ a, ∑ b, Y.1 a b * V a b = ∑ a, ∑ b, Y.1 a b * W a b)
    (X : Matrix n n ℂ) (h1 : P (unitaryLiePart ε X).1) (h2 : P (unitaryLiePart ε (-Complex.I • X)).1) :
    ∑ a, ∑ b, X a b * V a b = ∑ a, ∑ b, X a b * W a b := by
  rw [sum_unitaryLiePart ε X V, sum_unitaryLiePart ε X W, h _ h1, h _ h2]

/-! ## Derivatives of bumps and derivatives of smears -/

variable {φ : USign ε → ℂ}

/-- The weight `α̌(y) = α(y⁻¹)`. -/
def binv (α : Bumps ε) (y : USign ε) : ℂ := α.1.1 y⁻¹

theorem continuous_binv (α : Bumps ε) : Continuous (binv α) :=
  (SmoothU.continuous α.1).comp continuous_inv

theorem hasCompactSupport_binv (α : Bumps ε) : HasCompactSupport (binv α) :=
  α.2.comp_homeomorph (Homeomorph.inv _)

theorem smear_eq_wsmear (hφc : Continuous φ) (α : Bumps ε) : smear φ hφc α = wsmear (binv α) φ := by
  funext g
  rw [smear_apply φ hφc]
  rfl

/-- **Derivatives of bumps are derivatives of smears**: `smear φ (X α) = Σ X_ab V_ab` if `V` are the complexified
right derivatives of `smear φ α`. -/
theorem smear_bumpDeriv (hφc : Continuous φ) (α : Bumps ε) {V : n → n → USign ε → ℂ}
    (hV : HasRD (smear φ hφc α) V) (X : Matrix n n ℂ) (g : USign ε) :
    smear φ hφc (bumpDeriv X α) g = ∑ a, ∑ b, X a b * V a b g := by
  -- real directions
  have hreal : ∀ Y : unitaryLie (signMatrix ε), smear φ hφc (bumpDeriv Y.1 α) g = ∑ a, ∑ b, Y.1 a b * V a b g := by
    intro Y
    have h1 := hasDerivAt_smear φ α hφc (γ := fun t : ℝ => g * expU (t • Y)) (t := 0) (X := Y.1)
      (hasDerivAt_expU Y g 0)
    simp only [zero_smul, expU_zero, mul_one] at h1
    exact h1.unique (hV.2 Y g)
  have hX := eq_unitaryLiePart_add_I_smul ε X
  have e : smear φ hφc (bumpDeriv X α) g = smear φ hφc (bumpDeriv (unitaryLiePart ε X).1 α) g +
      Complex.I * smear φ hφc (bumpDeriv (unitaryLiePart ε (-Complex.I • X)).1 α) g := by
    conv_lhs => rw [hX]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [e, hreal, hreal]
  conv_rhs => rw [hX]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-! ## Compact directions -/

variable {D : n → n → USign ε → ℂ}

/-- `S_w ψ(g k) = ∫ w(y) ψ(g y k) dy` for `w` invariant under conjugation by `K`. -/
theorem wsmear_mul_k {w ψ : USign ε → ℂ}
    (hwc : ∀ (k : maxCompactU ε) (y : USign ε), w ((k : USign ε) * y * (k : USign ε)⁻¹) = w y)
    (k : maxCompactU ε) (g : USign ε) :
    wsmear w ψ (g * k) = ∫ y, w y * ψ (g * y * k) := by
  set F : USign ε → ℂ := fun y => w y * ψ (g * k * y)
  have e1 : ∫ z, F ((k : USign ε)⁻¹ * z * k) = ∫ y, F y := by
    have h1 := integral_mul_left_eq_self (μ := volume) (fun u => F (u * k)) (k : USign ε)⁻¹
    have h2 := integral_mul_right_eq_self (μ := volume) F (k : USign ε)
    rw [h1, h2]
  have e2 : ∀ z, F ((k : USign ε)⁻¹ * z * k) = w z * ψ (g * z * k) := by
    intro z
    have hk := hwc k⁻¹ z
    simp only [Subgroup.coe_inv, inv_inv] at hk
    simp only [F, hk]
    congr 2
    group
  rw [wsmear, ← e1]
  exact integral_congr_ae (Eventually.of_forall e2)

/-- **The derivative of a weighted smear in a block diagonal direction**, for a weight invariant under conjugation
by `K`: no twist. -/
theorem hasDerivAt_wsmear_k {ψ : USign ε → ℂ} (h : HasRD ψ D) (hψ : Continuous ψ) {w : USign ε → ℂ}
    (hw : Continuous w) (hws : HasCompactSupport w)
    (hwc : ∀ (k : maxCompactU ε) (y : USign ε), w ((k : USign ε) * y * (k : USign ε)⁻¹) = w y)
    {Y : unitaryLie (signMatrix ε)} (hY : IsBlockDiagS ε Y.1) (g : USign ε) :
    HasDerivAt (fun t : ℝ => wsmear w ψ (g * expU (t • Y))) (∑ a, ∑ b, Y.1 a b * wsmear w (D a b) g) 0 := by
  have e : ∀ t : ℝ, wsmear w ψ (g * expU (t • Y)) = ∫ y, w y * ψ (g * y * expU (t • Y)) := fun t =>
    wsmear_mul_k hwc ⟨_, expU_mem_maxCompactU hY t⟩ g
  simp only [e]
  have hd := hasDerivAt_integral_weight hw hws (Ψ := fun t y => ψ (g * y * expU (t • Y)))
    (Ψ' := fun t y => ∑ a, ∑ b, Y.1 a b * D a b (g * y * expU (t • Y)))
    (fun t => hψ.comp ((continuous_const.mul continuous_id).mul continuous_const))
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_const.mul
      ((h.1 a b).comp ((continuous_const.mul continuous_snd).mul
        (continuous_expU.comp (continuous_fst.smul continuous_const)))))
    (fun y t => h.hasDerivAt (g * y) Y t)
  simp only [zero_smul, expU_zero, mul_one] at hd
  refine hd.congr_deriv ?_
  have hint : ∀ a b, Integrable (fun y => w y * D a b (g * y)) volume := fun a b =>
    integrable_wsmear hw hws (h.1 a b) g
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ((hint a b).const_mul (Y.1 a b)).congr
    (Eventually.of_forall fun y => by ring)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => ((hint a b).const_mul (Y.1 a b)).congr
    (Eventually.of_forall fun y => by ring)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wsmear, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-! ## `K`-highest vectors and the Casimir operator for smears -/

/-- The derivatives of `smear φ α`. -/
def sV (D : n → n → USign ε → ℂ) (α : Bumps ε) (a b : n) (g : USign ε) : ℂ :=
  ∑ c, ∑ d, wsmear (tw (binv α) a b c d) (D c d) g

theorem hasRD_smear (hφc : Continuous φ) (hD : HasRD φ D) (α : Bumps ε) :
    HasRD (smear φ hφc α) (sV D α) := by
  rw [smear_eq_wsmear]
  exact hD.wsmear hφc (continuous_binv α) (hasCompactSupport_binv α)

theorem binv_conj {α : Bumps ε}
    (hα : ∀ (k : maxCompactU ε) (y : USign ε), α.1.1 ((k : USign ε) * y * (k : USign ε)⁻¹) = α.1.1 y)
    (k : maxCompactU ε) (y : USign ε) : binv α ((k : USign ε) * y * (k : USign ε)⁻¹) = binv α y := by
  simp only [binv, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  exact hα k y⁻¹

/-- **`K`-highest passes to smears**: for `α` invariant under conjugation by `K`, `ε_a = ε_b` and `D_ab = c φ`,
`smear φ (E_ab α) = c smear φ α`. -/
theorem smear_E_eq (hφc : Continuous φ) (hD : HasRD φ D) {α : Bumps ε}
    (hα : ∀ (k : maxCompactU ε) (y : USign ε), α.1.1 ((k : USign ε) * y * (k : USign ε)⁻¹) = α.1.1 y)
    {a b : n} (hab : ε a = ε b) {c : ℂ} (hc : ∀ g, D a b g = c * φ g) :
    smear φ hφc (bumpDeriv (Matrix.single a b 1) α) = c • smear φ hφc α := by
  funext g
  have hV := hasRD_smear hφc hD α
  rw [smear_bumpDeriv hφc α hV]
  -- compare with the untwisted derivatives in block diagonal directions
  have hK : ∀ Y : unitaryLie (signMatrix ε), IsBlockDiagS ε Y.1 →
      ∑ a, ∑ b, Y.1 a b * sV D α a b g = ∑ a, ∑ b, Y.1 a b * wsmear (binv α) (D a b) g := by
    intro Y hY
    have h1 := hasDerivAt_wsmear_k hD hφc (continuous_binv α) (hasCompactSupport_binv α) (binv_conj hα) hY g
    rw [← smear_eq_wsmear hφc] at h1
    exact (hV.2 Y g).unique h1
  have hE := isBlockDiagS_single (ε := ε) hab
  rw [sum_eq_of_real (V := fun a b => sV D α a b g) (W := fun a b => wsmear (binv α) (D a b) g) hK _
    (isBlockDiagS_unitaryLiePart hE) (isBlockDiagS_unitaryLiePart (isBlockDiagS_smul hE _)),
    sum_single a b (fun a b => wsmear (binv α) (D a b) g)]
  rw [Pi.smul_apply, smear_eq_wsmear hφc, smul_eq_mul, wsmear, wsmear, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hc]; ring)

/-- **The contraction** `Σ_ab (Q E_ab P) ⊗ (Q E_ba P) = Σ_ab E_ab ⊗ E_ba` for `Q P = 1`, in coordinates. -/
theorem casimir_contract {P Q : Matrix n n ℂ} (hQP : Q * P = 1) (T : n → n → n → n → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, (Q c b * P a d) * (Q e a * P b f) * T e f c d = ∑ c, ∑ d, T d c c d := by
  have hδ : ∀ i j, ∑ a, Q i a * P a j = if i = j then 1 else 0 := fun i j => by
    rw [← Matrix.mul_apply, hQP, Matrix.one_apply]
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, (Q c b * P a d) * (Q e a * P b f) * T e f c d
      = ∑ c, ∑ d, ∑ a, ∑ b, ∑ e, ∑ f, (Q c b * P a d) * (Q e a * P b f) * T e f c d := (sum4_comm _).symm
    _ = ∑ c, ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, (Q c b * P a d) * (Q e a * P b f) * T e f c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => (sum4_comm _).symm
    _ = ∑ c, ∑ d, ∑ e, ∑ f, ((∑ a, Q e a * P a d) * (∑ b, Q c b * P b f)) * T e f c d := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ c, ∑ d, T d c c d := by
        simp only [hδ, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp [Finset.sum_ite_eq']

/-- **The Casimir operator passes to smears.** -/
theorem smear_casimir (hφc : Continuous φ) (hD : HasRD φ D) {D2 : n → n → n → n → USign ε → ℂ}
    (hD2 : ∀ c d, HasRD (D c d) (fun a b => D2 a b c d)) {κ : ℂ} (hΩ : ∀ g, ∑ a, ∑ b, D2 a b b a g = κ * φ g)
    (α : Bumps ε) :
    smear φ hφc (∑ a, ∑ b, bumpDeriv (Matrix.single a b 1) (bumpDeriv (Matrix.single b a 1) α)) =
      κ • smear φ hφc α := by
  funext g
  set w := binv α
  have hw := continuous_binv α
  have hws := hasCompactSupport_binv α
  have hV := hasRD_smear hφc hD α
  -- the second derivatives
  have hV2 : ∀ a b, HasRD (fun g => sV D α b a g) (fun e f g => ∑ c, ∑ d, ∑ i, ∑ j,
      wsmear (tw (tw w b a c d) e f i j) (D2 i j c d) g) := by
    intro a b
    refine HasRD.sum Finset.univ fun c _ => ?_
    exact HasRD.sum Finset.univ fun d _ => (hD2 c d).wsmear (hD.1 c d) (continuous_tw hw b a c d)
      (hasCompactSupport_tw hws b a c d)
  have hfirst : ∀ a b, smear φ hφc (bumpDeriv (Matrix.single b a 1) α) = fun g => sV D α b a g := by
    intro a b
    funext g
    rw [smear_bumpDeriv hφc α hV, sum_single b a (fun a b => sV D α a b g)]
  have hsecond : ∀ a b, smear φ hφc (bumpDeriv (Matrix.single a b 1) (bumpDeriv (Matrix.single b a 1) α)) g =
      ∑ c, ∑ d, ∑ i, ∑ j, wsmear (tw (tw w b a c d) a b i j) (D2 i j c d) g := by
    intro a b
    have h2 := hV2 a b
    rw [← hfirst a b] at h2
    rw [smear_bumpDeriv hφc _ h2, sum_single a b]
  simp only [map_sum, Finset.sum_apply, hsecond]
  -- one integral
  have hint : ∀ a b c d i j, Integrable (fun y => tw (tw w b a c d) a b i j y * D2 i j c d (g * y)) volume :=
    fun a b c d i j => integrable_wsmear (continuous_tw (continuous_tw hw b a c d) a b i j)
      (hasCompactSupport_tw (hasCompactSupport_tw hws b a c d) a b i j) ((hD2 c d).1 i j) g
  have e1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, wsmear (tw (tw w b a c d) a b i j) (D2 i j c d) g =
      ∫ y, ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, tw (tw w b a c d) a b i j y * D2 i j c d (g * y) := by
    symm
    refine (integral_finsetSum _ fun a _ => ?_).trans (Finset.sum_congr rfl fun a _ => ?_)
    · exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint a b c d i j
    refine (integral_finsetSum _ fun b _ => ?_).trans (Finset.sum_congr rfl fun b _ => ?_)
    · exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint a b c d i j
    refine (integral_finsetSum _ fun c _ => ?_).trans (Finset.sum_congr rfl fun c _ => ?_)
    · exact integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hint a b c d i j
    refine (integral_finsetSum _ fun d _ => ?_).trans (Finset.sum_congr rfl fun d _ => ?_)
    · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint a b c d i j
    refine (integral_finsetSum _ fun i _ => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
    · exact integrable_finsetSum _ fun j _ => hint a b c d i j
    exact integral_finsetSum _ fun j _ => hint a b c d i j
  rw [e1, Pi.smul_apply, smear_eq_wsmear hφc, smul_eq_mul, wsmear, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hQP : ((y⁻¹ : USign ε) : Matrix n n ℂ) * (y : Matrix n n ℂ) = 1 := by simp
  have h := casimir_contract hQP (fun e f c d => w y * D2 e f c d (g * y))
  simp only [tw]
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, w y * (((y⁻¹ : USign ε) : Matrix n n ℂ) c b * (y : Matrix n n ℂ) a d) *
        (((y⁻¹ : USign ε) : Matrix n n ℂ) i a * (y : Matrix n n ℂ) b j) * D2 i j c d (g * y)
      = ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, (((y⁻¹ : USign ε) : Matrix n n ℂ) c b * (y : Matrix n n ℂ) a d) *
        (((y⁻¹ : USign ε) : Matrix n n ℂ) i a * (y : Matrix n n ℂ) b j) * (w y * D2 i j c d (g * y)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ c, ∑ d, w y * D2 d c c d (g * y) := h
    _ = κ * (w y * φ (g * y)) := by
        simp only [← Finset.mul_sum]
        rw [Finset.sum_comm, hΩ]
        ring

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
