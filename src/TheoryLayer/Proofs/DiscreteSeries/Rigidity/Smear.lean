import TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.Rigidity.KernelFixes

/-!
# Smears of a square integrable function, as smooth vectors of `L²(G)` (compact edition)

Untrusted proof code. A helper of `TheoryLayer.Proofs.DiscreteSeries.Rigidity`; it uses only Mathlib and the
imported compact edition. Let `G = U(diag ε)` with its Haar measure `volume` (left and right invariant), `R` the
right regular representation on `L²(G)` (`rightRegularL2`), and `φ` a continuous square integrable function.

* **Fubini** (`integrable_prod_mul`): for `w`, `φ` square integrable and `β` integrable,
  `(x, y) ↦ w(x) β(y) φ(x y)` is integrable on `G × G`, since `|w(x) φ(x y)| ≤ |w(x)|² + |φ(x y)|²` and the Haar
  measure is right invariant.
* **The `L²`-valued integral** `lint φ β = ∫ β(y) R(y)[φ] dy` is represented by `x ↦ ∫ β(y) φ(x y) dy`
  (`lint_ae`): both have the same integral over every set of finite measure (the inner product with its indicator),
  by Fubini.
* **Smears** (`smear φ α (g) = ∫ α(y⁻¹) φ(g y) dy` for a compactly supported smooth `α`) are square integrable
  (`memLp_smear`). The kernel of `α ↦ smear φ α` is stable under the right derivatives of bumps (`bumpDeriv`):
  derivatives of a smear fall on the bump (`rightDeriv_smear`). So the derivatives of bumps act on the space
  `SM φ` of smears (`sigma`, from `GlModule.onRange`), and `ι : SM φ → L²(G)` (`iota`, the class of a function)
  is equivariant: **`sigma` is the derived action of `R` along `ι`** (`isDerivedAction`). Indeed
  `R(g) ι(smear φ α) = ∫ α(y⁻¹) R(g y)[φ] dy` is the smear of the continuous `L²`-valued function `y ↦ R(y)[φ]`,
  and its derivative along `exp(t Y)` falls on the bump (`hasDerivAt_smear`), as in `toL2_spec` of the compact
  edition.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-! ## The right regular representation -/

/-- `R(y) f = f(· y)` almost everywhere. -/
theorem rightRegularL2_ae (y : USign ε) (f : USign ε →₂[volume] ℂ) :
    (rightRegularL2 y f : USign ε → ℂ) =ᵐ[volume] fun x => f (x * y) :=
  DomMulAct.smul_Lp_ae_eq _ f

/-- `R(y)` is an isometry. -/
theorem norm_rightRegularL2 (y : USign ε) (f : USign ε →₂[volume] ℂ) : ‖rightRegularL2 y f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving _ _

theorem continuous_rightRegularL2 (f : USign ε →₂[volume] ℂ) : Continuous fun y : USign ε => rightRegularL2 y f :=
  isUnitaryRep_rightRegularL2.continuous f

/-! ## Fubini -/

/-- **Fubini**: `(x, y) ↦ w(x) β(y) φ(x y)` is integrable on `G × G` for square integrable `w`, `φ` and integrable
`β`. -/
theorem integrable_prod_mul {w φ β : USign ε → ℂ} (hw : MemLp w 2 volume) (hφ : MemLp φ 2 volume)
    (hφc : Continuous φ) (hβ : Integrable β volume) :
    Integrable (fun p : USign ε × USign ε => w p.1 * (β p.2 * φ (p.1 * p.2))) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : USign ε × USign ε => w p.1 * (β p.2 * φ (p.1 * p.2)))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : USign ε × USign ε => w p.1) (volume.prod volume) :=
      hw.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun p : USign ε × USign ε => β p.2) (volume.prod volume) :=
      hβ.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : USign ε × USign ε => φ (p.1 * p.2)) (volume.prod volume) :=
      (hφc.comp continuous_mul).aestronglyMeasurable
    exact h1.mul (h2.mul h3)
  have hφy : ∀ y : USign ε, MemLp (fun x => φ (x * y)) 2 volume := fun y =>
    hφ.comp_measurePreserving (measurePreserving_mul_right volume y)
  have hw2 : Integrable (fun x => ‖w x‖ ^ 2) volume := hw.integrable_norm_pow two_ne_zero
  have hφ2 : Integrable (fun x => ‖φ x‖ ^ 2) volume := hφ.integrable_norm_pow two_ne_zero
  refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · refine ((hw.integrable_mul (hφy y)).const_mul (β y)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  · set C := (∫ x, ‖w x‖ ^ 2) + ∫ x, ‖φ x‖ ^ 2
    refine (hβ.norm.mul_const C).mono' hmeas.prod_swap.norm.integral_prod_right'
      (Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ ∫ x, ‖w x * (β y * φ (x * y))‖ := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hφy2 : Integrable (fun x => ‖φ (x * y)‖ ^ 2) volume := (hφy y).integrable_norm_pow two_ne_zero
    calc ∫ x, ‖w x * (β y * φ (x * y))‖
        ≤ ∫ x, ‖β y‖ * (‖w x‖ ^ 2 + ‖φ (x * y)‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hw2.add hφy2).const_mul _) (Eventually.of_forall fun x => ?_)
          simp only [norm_mul]
          have h1 : ‖w x‖ * ‖φ (x * y)‖ ≤ ‖w x‖ ^ 2 + ‖φ (x * y)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖w x‖ - ‖φ (x * y)‖), norm_nonneg (w x), norm_nonneg (φ (x * y))]
          nlinarith [norm_nonneg (β y)]
      _ = ‖β y‖ * C := by
          rw [integral_const_mul, integral_add hw2 hφy2,
            integral_mul_right_eq_self (fun x => ‖φ x‖ ^ 2) y]

/-! ## The `L²`-valued integral `∫ β(y) R(y)[φ] dy` -/

/-- `∫ β(y) R(y)[φ] dy`, in `L²(G)`. -/
def lint (φ : USign ε → ℂ) (hφ : MemLp φ 2 volume) (β : USign ε → ℂ) : USign ε →₂[volume] ℂ :=
  ∫ y, β y • rightRegularL2 y (hφ.toLp φ)

theorem integrable_lint_integrand {φ β : USign ε → ℂ} (hφ : MemLp φ 2 volume) (hβ : Integrable β volume) :
    Integrable (fun y => β y • rightRegularL2 y (hφ.toLp φ)) volume := by
  refine (hβ.norm.mul_const ‖hφ.toLp φ‖).mono'
    (hβ.aestronglyMeasurable.smul (continuous_rightRegularL2 _).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_smul, norm_rightRegularL2]

/-- **`∫ β(y) R(y)[φ] dy` is represented by `x ↦ ∫ β(y) φ(x y) dy`.** -/
theorem lint_ae {φ β : USign ε → ℂ} (hφ : MemLp φ 2 volume) (hφc : Continuous φ) (hβ : Integrable β volume) :
    (lint φ hφ β : USign ε → ℂ) =ᵐ[volume] fun x => ∫ y, β y * φ (x * y) := by
  have hprod : ∀ s : Set (USign ε), MeasurableSet s → volume s < ⊤ →
      Integrable (fun p : USign ε × USign ε => s.indicator (fun _ => (1 : ℂ)) p.1 * (β p.2 * φ (p.1 * p.2)))
        (volume.prod volume) := fun s hs hμs =>
    integrable_prod_mul (memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hμs.ne)) hφ hφc hβ
  have hind : ∀ s : Set (USign ε), ∀ x, (∫ y, s.indicator (fun _ => (1 : ℂ)) x * (β y * φ (x * y))) =
      s.indicator (fun x => ∫ y, β y * φ (x * y)) x := by
    intro s x
    by_cases hx : x ∈ s <;> simp [hx]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hμs => ?_) (fun s hs hμs => ?_)
    (fun s hs hμs => ?_)
  · have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
    exact ((Lp.memLp (lint φ hφ β)).restrict s).integrable one_le_two
  · have h := (hprod s hs hμs).integral_prod_left
    simp only [hind] at h
    exact (integrable_indicator_iff hs).1 h
  · rw [← L2.inner_indicatorConstLp_one hs hμs.ne, lint,
      ← integral_inner (integrable_lint_integrand hφ hβ)]
    have e1 : ∀ y : USign ε, inner ℂ (indicatorConstLp 2 hs hμs.ne (1 : ℂ))
        (β y • rightRegularL2 y (hφ.toLp φ)) = ∫ x, s.indicator (fun _ => (1 : ℂ)) x * (β y * φ (x * y)) := by
      intro y
      rw [inner_smul_right, L2.inner_indicatorConstLp_one hs hμs.ne, ← integral_const_mul,
        ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [rightRegularL2_ae y (hφ.toLp φ),
        (measurePreserving_mul_right volume y).quasiMeasurePreserving.ae_eq_comp hφ.coeFn_toLp] with x hx hx'
      by_cases hxs : x ∈ s
      · simp only [Set.indicator_of_mem hxs, one_mul, hx]
        rw [show ((hφ.toLp φ : USign ε → ℂ) (x * y)) = φ (x * y) from hx']
      · simp [Set.indicator_of_notMem hxs]
    simp only [e1]
    rw [← integral_integral_swap (hprod s hs hμs), ← integral_indicator hs]
    exact integral_congr_ae (Eventually.of_forall fun x => hind s x)

/-! ## Smears -/

variable {φ : USign ε → ℂ}

theorem integrable_bump_inv (α : Bumps ε) : Integrable (fun y : USign ε => α.1.1 y⁻¹) volume := by
  simpa using integrable_bump_inv_smul (fun _ : USign ε => (1 : ℂ)) α continuous_const

/-- The smear of `φ` is `lint φ α̌`, `α̌(y) = α(y⁻¹)`. -/
theorem smear_ae (hφ : MemLp φ 2 volume) (hφc : Continuous φ) (α : Bumps ε) :
    (lint φ hφ (fun y => α.1.1 y⁻¹) : USign ε → ℂ) =ᵐ[volume] smear φ hφc α := by
  filter_upwards [lint_ae hφ hφc (integrable_bump_inv α)] with x hx
  rw [hx, smear_apply φ hφc]
  rfl

/-- **Smears of square integrable functions are square integrable.** -/
theorem memLp_smear (hφ : MemLp φ 2 volume) (hφc : Continuous φ) (α : Bumps ε) :
    MemLp (smear φ hφc α) 2 volume :=
  (Lp.memLp _).ae_eq (smear_ae hφ hφc α)

/-! ## The space of smears and its derived action -/

variable (φ)

/-- **The space of smears** `{smear φ α}`. -/
abbrev SM (hφc : Continuous φ) : Submodule ℂ (USign ε → ℂ) := LinearMap.range (smear φ hφc)

theorem smear_ker (hφc : Continuous φ) (X : Matrix n n ℂ) (α : Bumps ε) (h : smear φ hφc α = 0) :
    smear φ hφc (bumpDeriv X α) = 0 := by
  rw [rightDeriv_smear φ hφc (f := 0) (by rw [h]; rfl) X, map_zero]
  rfl

/-- **The derivatives of bumps acting on smears**: `σ(X) smear φ α = smear φ (X α)`. -/
def sigma (hφc : Continuous φ) : GlModule n (SM φ hφc) :=
  (bumpDeriv.onRange (smear φ hφc) (smear_ker φ hφc)).1

theorem sigma_rangeRestrict (hφc : Continuous φ) (X : Matrix n n ℂ) (α : Bumps ε) :
    sigma φ hφc X ((smear φ hφc).rangeRestrict α) = (smear φ hφc).rangeRestrict (bumpDeriv X α) :=
  (bumpDeriv.onRange (smear φ hφc) (smear_ker φ hφc)).2 X α

variable {φ}

theorem memLp_of_mem (hφ : MemLp φ 2 volume) (hφc : Continuous φ) (m : SM φ hφc) : MemLp m.1 2 volume := by
  obtain ⟨α, hα⟩ := m.2
  rw [← hα]
  exact memLp_smear hφ hφc α

/-- **The class in `L²` of a smear.** -/
def iota (hφ : MemLp φ 2 volume) (hφc : Continuous φ) : SM φ hφc →ₗ[ℂ] (USign ε →₂[volume] ℂ) where
  toFun m := (memLp_of_mem hφ hφc m).toLp m.1
  map_add' m m' := by
    rw [← MemLp.toLp_add]
    rfl
  map_smul' c m := by
    rw [← MemLp.toLp_const_smul]
    rfl

theorem iota_rangeRestrict (hφ : MemLp φ 2 volume) (hφc : Continuous φ) (α : Bumps ε) :
    iota hφ hφc ((smear φ hφc).rangeRestrict α) = lint φ hφ (fun y => α.1.1 y⁻¹) := by
  refine Lp.ext ?_
  refine ((memLp_of_mem hφ hφc _).coeFn_toLp).trans ?_
  exact (smear_ae hφ hφc α).symm

/-- `R(g) (lint φ α̌) = smear (y ↦ R(y)[φ]) α g`. -/
theorem rightRegularL2_lint (hφ : MemLp φ 2 volume) (α : Bumps ε) (g : USign ε) :
    rightRegularL2 g (lint φ hφ (fun y => α.1.1 y⁻¹)) =
      smear (fun y => rightRegularL2 y (hφ.toLp φ)) (continuous_rightRegularL2 _) α g := by
  rw [smear_apply _ (continuous_rightRegularL2 _), lint, ← (rightRegularL2 g).integral_comp_comm
    (integrable_lint_integrand hφ (integrable_bump_inv α))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul, map_mul]
  rfl

/-- **`sigma` is the derived action of the right regular representation along `iota`.** -/
theorem isDerivedAction (hφ : MemLp φ 2 volume) (hφc : Continuous φ) :
    IsDerivedAction rightRegularL2 (iota hφ hφc) (sigma φ hφc) := by
  intro Y v
  obtain ⟨α, hα⟩ := v.2
  have hv : v = (smear φ hφc).rangeRestrict α := Subtype.ext hα.symm
  subst hv
  rw [sigma_rangeRestrict, iota_rangeRestrict, iota_rangeRestrict]
  have hγ : HasDerivAt (fun t : ℝ => (expU (t • Y) : USign ε).1.1) ((expU ((0 : ℝ) • Y) : USign ε).1.1 * Y) 0 := by
    simpa only [one_mul] using hasDerivAt_expU (J := signMatrix ε) Y 1 0
  have h := hasDerivAt_smear (fun y => rightRegularL2 y (hφ.toLp φ)) α (continuous_rightRegularL2 _) hγ
  simp only [zero_smul, expU_zero] at h
  rw [← rightRegularL2_lint, map_one, one_apply_eq_self] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact rightRegularL2_lint hφ α _

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
