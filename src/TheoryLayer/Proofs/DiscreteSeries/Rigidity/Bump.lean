import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Smear

/-!
# An approximate identity invariant under conjugation by `K` (compact edition)

Untrusted proof code. A helper of `TheoryLayer.Proofs.DiscreteSeries.Rigidity`; it uses only Mathlib and the
imported compact edition. On `G = U(diag ε)` with `K = G ∩ U(n)`:

* `q(X) = tr(X X*) = Σ |X_ij|²` (`frob`) is a smooth function of the matrix `X`, invariant under conjugation by
  unitary matrices (`frob_conj`).
* `β_j(g) = χ(1 − (j + 1) q(g − 1))` (`bumpR`), with `χ` the smooth transition function, is smooth, takes values
  in `[0, 1]`, equals `1` at `g = 1`, vanishes unless `q(g − 1) < 1/(j + 1)` and is invariant under conjugation by
  `K`. Its support is compact: `q(g − 1) ≤ 1` bounds every entry of `g`.
* `α_j = β_j / ∫ β_j(y⁻¹) dy` (`abump j`) is a bump (`Bumps ε`) with `∫ α_j(y⁻¹) dy = 1` (`integral_abump`),
  `α_j ≥ 0`, invariant under conjugation by `K` (`abump_conj`).
* **Approximate identity** (`tendsto_abump`): for continuous `Φ : G → E`, `∫ α_j(y⁻¹) Φ(y) dy → Φ(1)`, because
  `q(y − 1) → 0` forces `y → 1` (`tendsto_of_frob`).
-/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ContDiff

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-! ## The function `q(X) = tr(X X*)` -/

/-- `q(X) = Re tr(X X*) = Σ |X_ij|²`. -/
def frob (X : Matrix n n ℂ) : ℝ := (Matrix.trace (X * Xᴴ)).re

theorem frob_eq_sum (X : Matrix n n ℂ) : frob X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem frob_nonneg (X : Matrix n n ℂ) : 0 ≤ frob X := by
  rw [frob_eq_sum]
  positivity

theorem norm_entry_sq_le_frob (X : Matrix n n ℂ) (i j : n) : ‖X i j‖ ^ 2 ≤ frob X := by
  rw [frob_eq_sum]
  calc ‖X i j‖ ^ 2 ≤ ∑ j', ‖X i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖X i j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖X i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖X i' j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem frob_zero : frob (0 : Matrix n n ℂ) = 0 := by simp [frob]

theorem contDiff_frob : ContDiff ℝ ∞ (frob (n := n)) := by
  have h1 : ContDiff ℝ ∞ fun X : Matrix n n ℂ => X * Xᴴ := contDiff_id.mul (starL' ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun X : Matrix n n ℂ => Matrix.trace X :=
    ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ).contDiff
  exact Complex.reCLM.contDiff.comp (h2.comp h1)

/-- `q` is invariant under conjugation by a unitary matrix. -/
theorem frob_conj {k : Matrix n n ℂ} (hk : kᴴ * k = 1) (X : Matrix n n ℂ) : frob (k * X * kᴴ) = frob X := by
  unfold frob
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc Matrix.trace (k * X * kᴴ * (k * (Xᴴ * kᴴ))) = Matrix.trace (k * (X * Xᴴ) * kᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc kᴴ k, hk, Matrix.one_mul]
    _ = Matrix.trace (X * Xᴴ) := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk, Matrix.one_mul]

/-! ## The bumps -/

/-- `β_j(X) = χ(1 − (j + 1) q(X − 1))`. -/
def bumpR (j : ℕ) (X : Matrix n n ℂ) : ℝ := Real.smoothTransition (1 - (j + 1) * frob (X - 1))

theorem contDiff_bumpR (j : ℕ) : ContDiff ℝ ∞ (bumpR (n := n) j) := by
  have h : ContDiff ℝ ∞ fun X : Matrix n n ℂ => frob (X - 1) := contDiff_frob.comp (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul h))

theorem continuous_bumpR (j : ℕ) : Continuous (bumpR (n := n) j) :=
  (contDiff_bumpR j).continuous

theorem bumpR_nonneg (j : ℕ) (X : Matrix n n ℂ) : 0 ≤ bumpR j X := Real.smoothTransition.nonneg _

theorem bumpR_one (j : ℕ) : bumpR j (1 : Matrix n n ℂ) = 1 := by
  simp [bumpR, frob_zero]

theorem frob_lt_of_bumpR_ne_zero {j : ℕ} {X : Matrix n n ℂ} (h : bumpR j X ≠ 0) :
    frob (X - 1) < 1 / (j + 1) := by
  by_contra hc
  replace hc := not_lt.1 hc
  apply h
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hj : (0 : ℝ) < j + 1 := by positivity
  rw [div_le_iff₀ hj] at hc
  linarith

/-- The set `q(g − 1) ≤ c` is compact in `G`. -/
theorem isCompact_frob_le (c : ℝ) : IsCompact {g : USign ε | frob (g.1.1 - 1) ≤ c} := by
  have hC : IsCompact {X : Matrix n n ℂ | frob (X - 1) ≤ c} := by
    have hcl : IsClosed {X : Matrix n n ℂ | frob (X - 1) ≤ c} :=
      isClosed_le (contDiff_frob.continuous.comp (continuous_id.sub continuous_const)) continuous_const
    have hpi : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
        Metric.closedBall (0 : ℂ) (Real.sqrt c + 1)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine hpi.of_isClosed_subset hcl fun (X : Matrix n n ℂ) hX => ?_
    have hX' : frob (X - 1) ≤ c := hX
    refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖(X - 1) i j‖ ≤ Real.sqrt c :=
      Real.le_sqrt_of_sq_le ((norm_entry_sq_le_frob (X - 1) i j).trans hX')
    have h2 : ‖(1 : Matrix n n ℂ) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have e : X i j = (X - 1) i j + (1 : Matrix n n ℂ) i j := by
      rw [Matrix.sub_apply, sub_add_cancel]
    calc ‖X i j‖ = ‖(X - 1) i j + (1 : Matrix n n ℂ) i j‖ := by rw [← e]
      _ ≤ ‖(X - 1) i j‖ + ‖(1 : Matrix n n ℂ) i j‖ := norm_add_le _ _
      _ ≤ Real.sqrt c + 1 := add_le_add h1 h2
  exact isClosedEmbedding_U.isCompact_preimage hC

/-- `β_j` as a bump on `G`. -/
def bbump (j : ℕ) : Bumps ε :=
  ⟨⟨fun g => (bumpR j g.1.1 : ℂ), ⟨⟨fun X => (bumpR j X : ℂ), Complex.ofRealCLM.contDiff.comp (contDiff_bumpR j)⟩,
    rfl⟩⟩, HasCompactSupport.intro (isCompact_frob_le (1 / (j + 1))) fun g hg => by
      by_contra h
      apply hg
      exact (frob_lt_of_bumpR_ne_zero (fun h0 => h (by simp [h0]))).le⟩

/-- The mass `∫ β_j(y⁻¹) dy`. -/
def cmass (ε : n → ℤˣ) (j : ℕ) : ℝ := ∫ y : USign ε, bumpR j (y⁻¹).1.1

theorem integrable_bumpR_inv (j : ℕ) : Integrable (fun y : USign ε => bumpR j (y⁻¹).1.1) volume := by
  have h := integrable_bump_inv (bbump (ε := ε) j)
  have h' := h.re
  simpa [bbump] using h'

theorem cmass_pos (j : ℕ) : 0 < cmass ε j := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := 1) ?_ (integrable_bumpR_inv j)
    (fun y => bumpR_nonneg j _) ?_
  · exact (continuous_bumpR j).comp (U.continuous_mat.comp continuous_inv)
  · simp [bumpR_one]

/-- **The normalised bump** `α_j = β_j / ∫ β_j(y⁻¹) dy`. -/
def abump (ε : n → ℤˣ) (j : ℕ) : Bumps ε := ((cmass ε j)⁻¹ : ℂ) • bbump j

theorem abump_apply (j : ℕ) (g : USign ε) :
    (abump ε j).1.1 g = (((cmass ε j)⁻¹ * bumpR j g.1.1 : ℝ) : ℂ) := by
  simp [abump, bbump]

theorem abump_ne_zero {j : ℕ} {g : USign ε} (h : (abump ε j).1.1 g ≠ 0) : frob (g.1.1 - 1) < 1 / (j + 1) := by
  refine frob_lt_of_bumpR_ne_zero fun h0 => h ?_
  rw [abump_apply, h0, mul_zero, Complex.ofReal_zero]

/-- **`∫ α_j(y⁻¹) dy = 1`.** -/
theorem integral_abump (j : ℕ) : ∫ y : USign ε, (abump ε j).1.1 y⁻¹ = 1 := by
  simp only [abump_apply, Complex.ofReal_mul]
  rw [integral_const_mul, integral_complex_ofReal]
  rw [show (∫ y : USign ε, bumpR j (y⁻¹).1.1) = cmass ε j from rfl]
  have : (cmass ε j : ℂ) ≠ 0 := by exact_mod_cast (cmass_pos (ε := ε) j).ne'
  push_cast
  exact inv_mul_cancel₀ this

theorem norm_abump (j : ℕ) (g : USign ε) : ‖(abump ε j).1.1 g‖ = (cmass ε j)⁻¹ * bumpR j g.1.1 := by
  rw [abump_apply, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.2 (cmass_pos j).le) (bumpR_nonneg j _))]

/-- **`α_j` is invariant under conjugation by `K`.** -/
theorem abump_conj (j : ℕ) (k : maxCompactU ε) (g : USign ε) :
    (abump ε j).1.1 ((k : USign ε) * g * (k : USign ε)⁻¹) = (abump ε j).1.1 g := by
  have hk : (k.1.1.1)ᴴ * k.1.1.1 = 1 := by
    rw [← maxCompactU.coe_inv]
    simp
  have e0 : ((k : USign ε) * g * (k : USign ε)⁻¹).1.1 = k.1.1.1 * g.1.1 * (k.1.1.1)ᴴ := by
    rw [← maxCompactU.coe_inv]
    simp
  have hk' : k.1.1.1 * (k.1.1.1)ᴴ = 1 := by
    rw [← maxCompactU.coe_inv]
    simp
  have e : ((k : USign ε) * g * (k : USign ε)⁻¹).1.1 - 1 = k.1.1.1 * (g.1.1 - 1) * (k.1.1.1)ᴴ := by
    rw [e0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hk']
  have hb : bumpR j ((k : USign ε) * g * (k : USign ε)⁻¹).1.1 = bumpR j g.1.1 := by
    simp only [bumpR]
    rw [e, frob_conj hk]
  rw [abump_apply, abump_apply, hb]

/-! ## The approximate identity -/

/-- **`q(y − 1) → 0` forces `y → 1`**: every neighbourhood of `1` contains `{q(y − 1) < δ}` for some `δ > 0`. -/
theorem exists_frob_lt_subset {V : Set (USign ε)} (hV : V ∈ 𝓝 (1 : USign ε)) :
    ∃ δ > 0, ∀ y : USign ε, frob (y.1.1 - 1) < δ → y ∈ V := by
  have ht : Tendsto (fun y : USign ε => y) (comap (fun y : USign ε => frob (y.1.1 - 1)) (𝓝 0)) (𝓝 1) := by
    rw [isClosedEmbedding_U.isEmbedding.tendsto_nhds_iff]
    simp only [Function.comp_def]
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun y : USign ε => Real.sqrt (frob (y.1.1 - 1)))
        (comap (fun y : USign ε => frob (y.1.1 - 1)) (𝓝 0)) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_comap :
        Tendsto (fun y : USign ε => frob (y.1.1 - 1)) (comap (fun y : USign ε => frob (y.1.1 - 1)) (𝓝 0)) (𝓝 0))
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h0
    refine Real.le_sqrt_of_sq_le ?_
    have h := norm_entry_sq_le_frob (y.1.1 - 1) i j
    simpa [Matrix.sub_apply, Subgroup.coe_one, Units.val_one] using h
  obtain ⟨W, hW, hWV⟩ := ht hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨δ, hδ, fun y hy => hWV ?_⟩
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (frob_nonneg _)]
  exact hy

/-- **Approximate identity**: `∫ α_j(y⁻¹) Φ(y) dy → Φ(1)` for continuous `Φ`. -/
theorem tendsto_abump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : USign ε → E} (hΦ : Continuous Φ) :
    Tendsto (fun j => ∫ y, (abump ε j).1.1 y⁻¹ • Φ y) atTop (𝓝 (Φ 1)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hV : {y : USign ε | ‖Φ y⁻¹ - Φ 1‖ < η / 2} ∈ 𝓝 (1 : USign ε) := by
    have hc : ContinuousAt (fun y : USign ε => ‖Φ y⁻¹ - Φ 1‖) 1 :=
      ((hΦ.comp continuous_inv).sub continuous_const).norm.continuousAt
    exact hc.preimage_mem_nhds (Iio_mem_nhds (show ‖Φ (1 : USign ε)⁻¹ - Φ 1‖ < η / 2 by
      simpa using half_pos hη))
  obtain ⟨δ, hδ, hsub⟩ := exists_frob_lt_subset hV
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun j hj => ?_⟩
  have hj' : 1 / ((j : ℝ) + 1) < δ := by
    have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hint1 : Integrable (fun y : USign ε => (abump ε j).1.1 y⁻¹ • Φ y) volume :=
    integrable_bump_inv_smul Φ (abump ε j) hΦ
  have hint2 : Integrable (fun y : USign ε => (abump ε j).1.1 y⁻¹ • Φ 1) volume :=
    (integrable_bump_inv (abump ε j)).smul_const _
  have e1 : ∫ y : USign ε, (abump ε j).1.1 y⁻¹ • Φ 1 = Φ 1 := by
    rw [integral_smul_const, integral_abump, one_smul]
  rw [dist_eq_norm, ← e1, ← integral_sub hint1 hint2]
  have hb : ∀ y : USign ε, ‖(abump ε j).1.1 y⁻¹ • Φ y - (abump ε j).1.1 y⁻¹ • Φ 1‖ ≤
      (η / 2) * ((cmass ε j)⁻¹ * bumpR j (y⁻¹).1.1) := by
    intro y
    rw [← smul_sub, norm_smul, norm_abump, mul_comm]
    by_cases h0 : (abump ε j).1.1 y⁻¹ = 0
    · have : (cmass ε j)⁻¹ * bumpR j (y⁻¹).1.1 = 0 := by
        rw [← norm_abump, h0, norm_zero]
      rw [this, mul_zero, mul_zero]
    · have hy : y⁻¹ ∈ {y : USign ε | ‖Φ y⁻¹ - Φ 1‖ < η / 2} :=
        hsub _ ((abump_ne_zero h0).trans hj')
      simp only [Set.mem_ofPred_eq, inv_inv] at hy
      exact mul_le_mul_of_nonneg_right hy.le (mul_nonneg (inv_nonneg.2 (cmass_pos j).le) (bumpR_nonneg j _))
  calc ‖∫ y, ((abump ε j).1.1 y⁻¹ • Φ y - (abump ε j).1.1 y⁻¹ • Φ 1)‖
      ≤ ∫ y : USign ε, (η / 2) * ((cmass ε j)⁻¹ * bumpR j (y⁻¹).1.1) :=
        norm_integral_le_of_norm_le (((integrable_bumpR_inv j).const_mul _).const_mul _)
          (Eventually.of_forall hb)
    _ = η / 2 := by
        rw [integral_const_mul, integral_const_mul, show (∫ y : USign ε, bumpR j (y⁻¹).1.1) = cmass ε j from rfl,
          inv_mul_cancel₀ (cmass_pos j).ne', mul_one]
    _ < η := half_lt_self hη

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
