import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Psi

/-!
# The function `f(g) = ∫_K conj(ψ(g k)) τ(k) w dk` (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. For a representation `ρ` of `K` on
`ℂ^V` (given by matrices) and a vector `w`:

* `fvec l ρ w M v = conj (∫_K ψ(M k) conj((ρ(k) w)_v) dk)`, defined for every matrix `M`;
* `contDiffOn_fvec`: it is smooth (over `ℝ`) on the open set `goodSet l`, which contains `U(J)`;
* `fvec_covariant`: `ρ(k₀) f(g k₀) = f(g)`;
* `norm_fvec_le`: `|f(g)_v| ≤ C (2/‖g‖)^c` on `U(J)`, from the decay of `ψ`;
* `exists_fvec_one_ne_zero`: `f(1) ≠ 0` for some `w`, if `ρ` is conjugate to a representation with a coefficient
  equal to `m_Λ`.
-/

noncomputable section

open MeasureTheory ComplexConjugate Matrix Filter Topology Matrix.Norms.L2Operator

namespace TheoryLayer.Proofs.DiscreteSeries.Psi

variable {n : Type} [Fintype n] {ε : n → ℤˣ} (l : HCParam ε) {V : Type} [Fintype V]

theorem analyticAt_psiInt {c : maxCompactU ε → ℂ} (hc : Continuous c) {M : Matrix n n ℂ} (hM : M ∈ goodSet l) :
    AnalyticAt ℂ (psiInt l c) M := by
  have hι : Continuous fun k : maxCompactU ε => (kmat k, c k) := by fun_prop
  refine (IsAnalyticFamily.of_analyticAt hι
    (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => l.dsCoeff (q.1 * q.2.1) * q.2.2) (p := M) (fun k => ?_)
    ).analyticAt_integral (haarK ε)
  have h1 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1) (M, (kmat k, c k)) := by
    fun_prop
  have h2 : AnalyticAt ℂ l.dsCoeff ((fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1)
      (M, (kmat k, c k))) := hM k
  have h3 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => l.dsCoeff (q.1 * q.2.1))
      (M, (kmat k, c k)) :=
    AnalyticAt.comp (g := l.dsCoeff) (f := fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1) h2 h1
  have h4 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.2.2) (M, (kmat k, c k)) := by
    fun_prop
  exact h3.mul h4

/-- **The function**: `f(M)_v = conj (∫_K ψ(M k) conj((ρ(k) w)_v) dk) = ∫_K conj(ψ(M k)) (ρ(k) w)_v dk`. -/
def fvec (ρ : maxCompactU ε → Matrix V V ℂ) (w : V → ℂ) (M : Matrix n n ℂ) : V → ℂ :=
  fun v => conj (psiInt l (fun k => conj ((ρ k *ᵥ w) v)) M)

variable {l}

theorem contDiffOn_fvec {ρ : maxCompactU ε → Matrix V V ℂ} (hρ : Continuous ρ) (w : V → ℂ) :
    ContDiffOn ℝ ⊤ (fvec l ρ w) (goodSet l) := by
  rw [contDiffOn_pi]
  intro v M hM
  have hc : Continuous fun k => conj ((ρ k *ᵥ w) v) := by fun_prop
  have h1 : ContDiffAt ℂ ⊤ (psiInt l (fun k => conj ((ρ k *ᵥ w) v))) M := (analyticAt_psiInt l hc hM).contDiffAt
  have h2 : ContDiffAt ℝ ⊤ (psiInt l (fun k => conj ((ρ k *ᵥ w) v))) M := h1.restrict_scalars ℝ
  exact ((Complex.conjCLE.contDiff.contDiffAt).comp M h2).contDiffWithinAt


theorem continuous_dsCoeff_comp {M : Matrix n n ℂ} (hM : M ∈ goodSet l) :
    Continuous fun k : maxCompactU ε => l.dsCoeff (M * kmat k) := by
  rw [continuous_iff_continuousAt]
  intro k
  exact ContinuousAt.comp (g := l.dsCoeff) (f := fun k : maxCompactU ε => M * kmat k) (hM k).continuousAt
    (by fun_prop : Continuous fun k : maxCompactU ε => M * kmat k).continuousAt

theorem mul_kmat_mem_goodSet {M : Matrix n n ℂ} (hM : M ∈ goodSet l) (k₀ : maxCompactU ε) :
    M * kmat k₀ ∈ goodSet l := fun k => by
  have := hM (k₀ * k)
  rwa [show kmat (k₀ * k) = kmat k₀ * kmat k from rfl, ← mul_assoc] at this

/-- `f` as a vector-valued integral. -/
theorem fvec_eq_integral {ρ : maxCompactU ε → Matrix V V ℂ} (hρ : Continuous ρ) (w : V → ℂ) {M : Matrix n n ℂ}
    (hM : M ∈ goodSet l) :
    fvec l ρ w M = ∫ k, conj (l.dsCoeff (M * kmat k)) • (ρ k *ᵥ w) ∂haarK ε := by
  have hψ := continuous_dsCoeff_comp hM
  have hint : Integrable (fun k => conj (l.dsCoeff (M * kmat k)) • (ρ k *ᵥ w)) (haarK ε) :=
    ((Complex.continuous_conj.comp hψ).smul (hρ.matrix_mulVec continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  funext v
  have e := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : V => ℂ) v).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at e
  rw [← e]
  simp only [fvec, psiInt, Pi.smul_apply, smul_eq_mul]
  rw [← integral_conj]
  congr 1
  funext k
  simp [mul_comm]

/-- **Covariance**: `ρ(k₀) f(M k₀) = f(M)`. -/
theorem fvec_covariant {ρ : maxCompactU ε → Matrix V V ℂ} (hρ : Continuous ρ)
    (hmul : ∀ a b, ρ (a * b) = ρ a * ρ b) (w : V → ℂ) {M : Matrix n n ℂ} (hM : M ∈ goodSet l)
    (k₀ : maxCompactU ε) : ρ k₀ *ᵥ fvec l ρ w (M * kmat k₀) = fvec l ρ w M := by
  have hM' := mul_kmat_mem_goodSet hM k₀
  have hψ := continuous_dsCoeff_comp hM'
  have hint : Integrable (fun k => conj (l.dsCoeff (M * kmat k₀ * kmat k)) • (ρ k *ᵥ w)) (haarK ε) :=
    ((Complex.continuous_conj.comp hψ).smul (hρ.matrix_mulVec continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [fvec_eq_integral hρ w hM', fvec_eq_integral hρ w hM]
  have e := (Matrix.mulVecLin (ρ k₀)).toContinuousLinearMap.integral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at e
  rw [← e]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hmul]
  have e : ∀ k, (M * kmat k₀ * kmat k) = M * kmat (k₀ * k) := fun k => by
    rw [mul_assoc]; rfl
  simp_rw [e]
  exact integral_mul_left_eq_self (fun k => conj (l.dsCoeff (M * kmat k)) • (ρ k *ᵥ w)) k₀

theorem kmat_mem_unitary (k : maxCompactU ε) : kmat k ∈ unitary (Matrix n n ℂ) :=
  U_one_mem_unitaryGroup ⟨_, k.2⟩

/-- **The decay of `f`**: `|f(g)_v| ≤ C (2/‖g‖)^c` on `U(J)`, for `c` at most the gap. -/
theorem exists_norm_fvec_le [Nonempty n] {h : ℝ} (hg : l.HasGap h) {c : ℕ} (hc : (c : ℝ) ≤ h)
    {ρ : maxCompactU ε → Matrix V V ℂ} (hρ : Continuous ρ) (w : V → ℂ) :
    ∃ C, ∀ (g : USign ε) v, ‖fvec l ρ w g.1.1 v‖ ≤ C * (2 / ‖g.1.1‖) ^ c := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := maxCompactU ε)).exists_bound_of_continuousOn
    (f := fun k => ρ k *ᵥ w) (by fun_prop)
  refine ⟨C, fun g v => ?_⟩
  simp only [fvec, psiInt, Complex.norm_conj]
  have hb : ∀ k : maxCompactU ε, ‖l.dsCoeff (g.1.1 * kmat k) * conj ((ρ k *ᵥ w) v)‖ ≤ C * (2 / ‖g.1.1‖) ^ c := by
    intro k
    have h1 : ‖l.dsCoeff (g.1.1 * kmat k)‖ ≤ (2 / ‖g.1.1‖) ^ c := by
      have := norm_dsCoeff_le_pow hg hc (g * k.1)
      rwa [show ((g * k.1 : USign ε) : Matrix n n ℂ) = g.1.1 * kmat k from rfl,
        CStarRing.norm_mul_mem_unitary _ (kmat_mem_unitary k)] at this
    have h2 : ‖conj ((ρ k *ᵥ w) v)‖ ≤ C := by
      rw [Complex.norm_conj]
      exact (norm_le_pi_norm (ρ k *ᵥ w) v).trans (hC k (Set.mem_univ _))
    rw [norm_mul, mul_comm C]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have := norm_integral_le_of_norm_le_const (μ := haarK ε) (Eventually.of_forall hb)
  simpa using this


theorem continuous_fderiv_comp {M : Matrix n n ℂ} (hM : M ∈ goodSet l) (Y : Matrix n n ℂ) :
    Continuous fun k : maxCompactU ε => fderiv ℂ l.dsCoeff (M * kmat k) (Y * kmat k) := by
  have hW : IsOpen {x | AnalyticAt ℂ l.dsCoeff x} := isOpen_analyticAt ℂ _
  have hcd : ContDiffOn ℂ ⊤ l.dsCoeff {x | AnalyticAt ℂ l.dsCoeff x} := fun x hx =>
    (hx.contDiffAt (n := ⊤)).contDiffWithinAt
  have hcont := hcd.continuousOn_fderiv_of_isOpen hW (by simp)
  have h1 : Continuous fun k : maxCompactU ε => fderiv ℂ l.dsCoeff (M * kmat k) :=
    hcont.comp_continuous (by fun_prop) (fun k => hM k)
  exact h1.clm_apply (by fun_prop)

/-- **The derivative of `f`**: `(df(M) Y)_v = conj (∫_K dψ(M k)(Y k) conj((ρ(k) w)_v) dk)`. -/
theorem fderiv_fvec_apply {ρ : maxCompactU ε → Matrix V V ℂ} (hρ : Continuous ρ) (w : V → ℂ) {M : Matrix n n ℂ}
    (hM : M ∈ goodSet l) (Y : Matrix n n ℂ) (v : V) :
    fderiv ℝ (fvec l ρ w) M Y v =
      conj (∫ k, fderiv ℂ l.dsCoeff (M * kmat k) (Y * kmat k) * conj ((ρ k *ᵥ w) v) ∂haarK ε) := by
  have hD : ∀ v : V, ∃ D : Matrix n n ℂ →L[ℂ] ℂ, HasFDerivAt (psiInt l (fun k => conj ((ρ k *ᵥ w) v))) D M ∧
      ∀ Y, D Y = ∫ k, fderiv ℂ l.dsCoeff (M * kmat k) (Y * kmat k) * conj ((ρ k *ᵥ w) v) ∂haarK ε :=
    fun v => hasFDerivAt_psiInt l (by fun_prop) hM
  choose D hD hDY using hD
  have hF : HasFDerivAt (fvec l ρ w)
      (ContinuousLinearMap.pi fun v => (Complex.conjCLE.toContinuousLinearMap).comp ((D v).restrictScalars ℝ)) M := by
    rw [hasFDerivAt_pi]
    intro v
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp M ((hD v).restrictScalars ℝ)
  rw [hF.fderiv]
  simp [hDY]

/-- **The complexified derivative of `f`**: `df(M)(A) + i df(M)(B) = ∫_K conj(dψ(M k)((A − i B) k)) (ρ(k) w) dk`. -/
theorem fderiv_fvec_complex {ρ : maxCompactU ε → Matrix V V ℂ} (hρ : Continuous ρ) (w : V → ℂ) {M : Matrix n n ℂ}
    (hM : M ∈ goodSet l) (A B : Matrix n n ℂ) (v : V) :
    fderiv ℝ (fvec l ρ w) M A v + Complex.I * fderiv ℝ (fvec l ρ w) M B v =
      ∫ k, conj (fderiv ℂ l.dsCoeff (M * kmat k) ((A - Complex.I • B) * kmat k)) * (ρ k *ᵥ w) v ∂haarK ε := by
  rw [fderiv_fvec_apply hρ w hM, fderiv_fvec_apply hρ w hM, ← integral_conj, ← integral_conj,
    ← integral_const_mul, ← integral_add]
  · congr 1
    funext k
    simp only [sub_mul, smul_mul_assoc, map_sub, map_smul, map_mul, Complex.conj_conj, smul_eq_mul]
    simp only [Complex.conj_I]
    ring
  · exact integrable_on_K (Complex.continuous_conj.comp ((continuous_fderiv_comp hM A).mul
      (Complex.continuous_conj.comp ((continuous_apply v).comp (hρ.matrix_mulVec continuous_const)))))
  · exact integrable_on_K (continuous_const.mul (Complex.continuous_conj.comp ((continuous_fderiv_comp hM B).mul
      (Complex.continuous_conj.comp ((continuous_apply v).comp (hρ.matrix_mulVec continuous_const))))))


/-- The linear functional `x ↦ ℓ ⬝ (T' x)`. -/
def coefCLM {d : Type} [Fintype d] (ℓ : d → ℂ) (T' : Matrix d V ℂ) : (V → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ℓ ⬝ᵥ (T' *ᵥ x)
      map_add' := fun x y => by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c x => by simp [Matrix.mulVec_smul, dotProduct_smul] }

/-- **`f(1) ≠ 0` for a suitable `w`**, if `ρ` is conjugate (by `T`, with left inverse `T'`) to a representation `S`
with a coefficient `ℓ(S(k) u)` equal to `m_Λ(k)`. -/
theorem exists_fvec_one_ne_zero {h : ℝ} (hg : l.HasGap h) {ρ : maxCompactU ε → Matrix V V ℂ} (hρ : Continuous ρ)
    {d : Type} [Fintype d] (S : maxCompactU ε → Matrix d d ℂ) (T : Matrix V d ℂ) (T' : Matrix d V ℂ)
    (hTT : T' * T = 1) (hρS : ∀ k, ρ k * T = T * S k) (ℓ u : d → ℂ)
    (hcoef : ∀ k, ℓ ⬝ᵥ (S k *ᵥ u) = weightMinors l.lowestKType (kmat k)) :
    ∃ w, fvec l ρ w 1 ≠ 0 := by
  refine ⟨T *ᵥ u, fun h0 => ?_⟩
  have h1 : (1 : Matrix n n ℂ) ∈ goodSet l := by simpa using mem_goodSet l 1
  have hψ := continuous_dsCoeff_comp h1
  have hint : Integrable (fun k => conj (l.dsCoeff (1 * kmat k)) • (ρ k *ᵥ (T *ᵥ u))) (haarK ε) :=
    ((Complex.continuous_conj.comp hψ).smul (hρ.matrix_mulVec continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [fvec_eq_integral hρ _ h1] at h0
  have h2 := congrArg (coefCLM ℓ T') h0
  rw [← (coefCLM ℓ T').integral_comp_comm hint, map_zero] at h2
  have e : ∀ k : maxCompactU ε, coefCLM ℓ T' (conj (l.dsCoeff (1 * kmat k)) • (ρ k *ᵥ (T *ᵥ u))) =
      ((‖weightMinors l.lowestKType (kmat k)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    have hk : l.dsCoeff (kmat k) = weightMinors l.lowestKType (kmat k) :=
      dsCoeff_of_mem_maxCompactU hg k.2
    simp only [coefCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVec_smul, dotProduct_smul, Matrix.mulVec_mulVec, hρS, ← Matrix.mul_assoc, hTT,
      Matrix.one_mul, hcoef, hk, smul_eq_mul]
    rw [Complex.conj_mul']
    push_cast; ring
  simp_rw [e] at h2
  rw [integral_complex_ofReal] at h2
  have h3 := kTypeNormSq_pos l.lowestKType
  have h4 : (∫ k, ‖weightMinors l.lowestKType (kmat k)‖ ^ 2 ∂haarK ε) = l.lowestKType.kTypeNormSq := rfl
  rw [h4] at h2
  exact h3.ne' (Complex.ofReal_eq_zero.1 h2)

end TheoryLayer.Proofs.DiscreteSeries.Psi
