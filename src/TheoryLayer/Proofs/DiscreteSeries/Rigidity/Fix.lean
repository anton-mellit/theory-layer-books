import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Highest

/-!
# The discrete series projector fixes a `K`-highest Casimir eigenfunction (compact edition)

Untrusted proof code. A helper of `TheoryLayer.Proofs.DiscreteSeries.Rigidity`; it uses only Mathlib and the
imported compact edition.

**Theorem** (`integral_dsKernel_mul_eq`). Let `l = 2λ` have the gap `500 n³` (`l.HasLargeGap 0`), `n ≥ 1`, and let
`φ` be a continuous square integrable function on `G = U(diag ε)` with continuous complexified right derivatives
`D a b = R_{E_ab} φ` and `D2 a b c d = R_{E_ab} R_{E_cd} φ` (in the sense of `HasRD`), such that

* `Ω φ = κ φ` for the Casimir operator `Ω = Σ_ab R_{E_ab} R_{E_ba}` and a real `κ ≥ |λ|² − |ρ|²`
  (`HCParam.casimirValue`);
* `φ` is right `K`-highest of weight `Λ = l.lowestKType`: `R_{E_aa} φ = Λ_a φ`, and `R_{E_ab} φ = 0` for `a ≠ b`,
  `ε_a = ε_b`, `l_b < l_a`.

Then `∫ e(y) φ(x y) dy = φ(x)` for every `x`, with `e = e_λ = deg_λ conj(ψ_λ)` (`HCParam.dsKernel`).

Proof. The smears `v_j = smear φ α_j` by the approximate identity `α_j` (`abump`) are `K`-highest of weight `Λ`
(`smear_E_eq`, `α_j` is invariant under conjugation by `K`) with `Ω v_j = κ v_j` (`smear_casimir`), in the
space of smears with the derived action of the right regular representation `R` on `L²(G)` (`isDerivedAction`). The
rigidity theorem of the compact edition (`integratedRep_fix_of_isKHighest`, with `f = e`) gives `R(e) ι v_j = ι v_j`.
As `j → ∞`, `ι v_j = ∫ α_j(y⁻¹) R(y)[φ] dy → [φ]` (`tendsto_abump`), and `R(e)` is continuous: `R(e)[φ] = [φ]`.
Finally `R(e)[φ] = ∫ e(y) R(y)[φ] dy` is represented by `u(x) = ∫ e(y) φ(x y) dy` (`lint_ae`), which is continuous
(`u(x) = ⟨R(x)[e], [φ ∘ inv]⟩`, using `e(g⁻¹) = conj e(g)`), so `u = φ` everywhere.
-/

noncomputable section

open MeasureTheory Filter Topology Matrix ComplexConjugate
open scoped Matrix.Norms.L2Operator

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

set_option linter.unusedSectionVars false

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-! ## The function `u(x) = ∫ e(y) φ(x y) dy` is continuous -/

section Cont

variable [Nonempty n] {l : HCParam ε} {A : ℕ} (hg : l.HasLargeGap A)

include hg in
theorem memLp_dsKernel : MemLp l.dsKernel 2 volume := by
  have hd := formalDegree_pos hg
  have hi : Integrable l.dsKernel volume := hg.isIdempotentKernel_dsKernel.integrable
  have hc : Continuous l.dsKernel := continuous_dsKernel
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (hi.norm.const_mul l.formalDegree).mono' (hc.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  have hb : ‖l.dsKernel g‖ ≤ l.formalDegree := by
    rw [HCParam.dsKernel, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact mul_le_of_le_one_right hd.le (norm_dsCoeff_le_one (hg : l.HasGap _) g)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

include hg in
/-- **`u(x) = ∫ e(y) φ(x y) dy` is continuous**: it is `⟨R(x)[e], [φ ∘ inv]⟩`. -/
theorem continuous_integral_dsKernel_mul {φ : USign ε → ℂ} (hφ : MemLp φ 2 volume) :
    Continuous fun x : USign ε => ∫ y, l.dsKernel y * φ (x * y) := by
  have he := memLp_dsKernel hg
  have hφi : MemLp (fun y : USign ε => φ y⁻¹) 2 volume :=
    hφ.comp_measurePreserving (Measure.measurePreserving_inv volume)
  have hk := hg.isIdempotentKernel_dsKernel
  have e : ∀ x : USign ε, ∫ y, l.dsKernel y * φ (x * y) =
      inner ℂ (rightRegularL2 x (he.toLp l.dsKernel)) (hφi.toLp fun y => φ y⁻¹) := by
    intro x
    rw [L2.inner_def]
    have h1 : (fun y => inner ℂ ((rightRegularL2 x (he.toLp l.dsKernel) : USign ε → ℂ) y)
        ((hφi.toLp fun y => φ y⁻¹ : USign ε → ℂ) y)) =ᵐ[volume] fun y => l.dsKernel (x⁻¹ * y⁻¹) * φ y⁻¹ := by
      filter_upwards [rightRegularL2_ae x (he.toLp l.dsKernel),
        (measurePreserving_mul_right volume x).quasiMeasurePreserving.ae_eq_comp he.coeFn_toLp,
        hφi.coeFn_toLp] with y h1 h2 h3
      rw [RCLike.inner_apply, h1, h3]
      rw [show ((he.toLp l.dsKernel : USign ε → ℂ) (y * x)) = l.dsKernel (y * x) from h2]
      rw [← hk.apply_inv, _root_.mul_inv_rev, mul_comm]
    rw [integral_congr_ae h1]
    have h2 := integral_inv_eq_self (fun y => l.dsKernel (x⁻¹ * y) * φ y) volume
    rw [h2]
    have h3 := integral_mul_left_eq_self (μ := volume) (fun y => l.dsKernel (x⁻¹ * y) * φ y) x
    simp only [inv_mul_cancel_left] at h3
    exact h3
  simp only [e]
  exact (continuous_rightRegularL2 _).inner continuous_const

end Cont

/-! ## The main theorem -/

/-- **The discrete series projector fixes a `K`-highest Casimir eigenfunction.** Let `l` have the gap `500 n³`,
`φ` be continuous and square integrable with complexified right derivatives `D = R φ` and `D2 = R R φ`, with
`Σ_ab R_{E_ab} R_{E_ba} φ = κ φ`, `κ ≥ casimirValue l`, and `φ` right `K`-highest of weight `l.lowestKType`. Then
`∫ e_λ(y) φ(x y) dy = φ(x)`. -/
theorem integral_dsKernel_mul_eq [Nonempty n] {l : HCParam ε} (hg : l.HasLargeGap 0)
    {φ : USign ε → ℂ} (hφc : Continuous φ) (hφ : MemLp φ 2 volume)
    {D : n → n → USign ε → ℂ} (hD : HasRD φ D) {D2 : n → n → n → n → USign ε → ℂ}
    (hD2 : ∀ c d, HasRD (D c d) (fun a b => D2 a b c d)) {κ : ℝ} (hΩ : ∀ g, ∑ a, ∑ b, D2 a b b a g = κ * φ g)
    (hκ : l.casimirValue ≤ κ)
    (hK : ∀ a b, ε a = ε b → l b ≤ l a → ∀ g, D a b g = (if a = b then (l.lowestKType a : ℂ) else 0) * φ g)
    (x : USign ε) : ∫ y, l.dsKernel y * φ (x * y) = φ x := by
  set σ := sigma φ hφc
  set ι := iota hφ hφc
  set v : ℕ → SM φ hφc := fun j => (smear φ hφc).rangeRestrict (abump ε j) with hvdef
  have hd : IsDerivedAction rightRegularL2 ι σ := isDerivedAction hφ hφc
  -- the smears are `K`-highest
  have hv : ∀ j, l.IsKHighest σ l.lowestKType (v j) := by
    intro j
    refine HCParam.IsKHighest.of_E_eq_smul fun a b hab hl => ?_
    rw [GlModule.E, hvdef, sigma_rangeRestrict]
    apply Subtype.ext
    show smear φ hφc (bumpDeriv _ (abump ε j)) = _ • smear φ hφc (abump ε j)
    exact smear_E_eq hφc hD (abump_conj j) hab (hK a b hab hl)
  -- the Casimir eigenvalue
  have hc : ∀ j, ι (σ.casimirK 1 (v j)) = (κ : ℂ) • ι (v j) := by
    intro j
    rw [← map_smul]
    congr 1
    have hfilt : ∀ a : n, (Finset.univ.filter fun b => (1 : n → ℤˣ) a = (1 : n → ℤˣ) b) = Finset.univ :=
      fun a => Finset.filter_true_of_mem fun b _ => rfl
    have e : σ.casimirK 1 (v j) = ∑ a, ∑ b, σ.E a b (σ.E b a (v j)) := by
      simp only [GlModule.casimirK, GlModule.casimir, hfilt]
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [LinearMap.sum_apply]
      rfl
    have e2 : ∀ a b, σ.E a b (σ.E b a (v j)) = (smear φ hφc).rangeRestrict
        (bumpDeriv (Matrix.single a b 1) (bumpDeriv (Matrix.single b a 1) (abump ε j))) := by
      intro a b
      rw [GlModule.E, GlModule.E, hvdef, sigma_rangeRestrict, sigma_rangeRestrict]
    rw [e]
    simp only [e2, ← map_sum]
    apply Subtype.ext
    show smear φ hφc _ = (κ : ℂ) • smear φ hφc (abump ε j)
    exact smear_casimir hφc hD hD2 hΩ (abump ε j)
  -- the rigidity theorem
  have hf : Integrable (fun g : USign ε => l.dsKernel g * ‖(g : Matrix n n ℂ)‖ ^ 0) volume :=
    hg.integrable_norm_pow_smul_dsKernel
  have hfix : ∀ j, integratedRep rightRegularL2 l.dsKernel (ι (v j)) = ι (v j) := fun j =>
    integratedRep_fix_of_isKHighest hg isUnitaryRep_rightRegularL2 hd hf (hv j) (hc j) hκ
      hg.isIdempotentKernel_dsKernel.convolution_self
  -- the limit
  have hlim : Tendsto (fun j => ι (v j)) atTop (𝓝 (hφ.toLp φ)) := by
    have h := tendsto_abump (ε := ε) (continuous_rightRegularL2 (hφ.toLp φ))
    simp only [map_one, one_apply_eq_self] at h
    refine h.congr fun j => ?_
    exact (iota_rangeRestrict hφ hφc (abump ε j)).symm
  set P := integratedRep rightRegularL2 l.dsKernel
  have hP : P (hφ.toLp φ) = hφ.toLp φ := by
    have h1 : Tendsto (fun j => P (ι (v j))) atTop (𝓝 (P (hφ.toLp φ))) := (P.continuous.tendsto _).comp hlim
    simp only [hfix] at h1
    exact tendsto_nhds_unique h1 hlim
  -- identification of `R(e)[φ]`
  have hPe : P (hφ.toLp φ) = lint φ hφ l.dsKernel := by
    have := map_integratedRep isUnitaryRep_rightRegularL2 hf (ContinuousLinearMap.id ℂ _) (hφ.toLp φ)
    simp only [ContinuousLinearMap.coe_id', id_eq] at this
    exact this
  have hae : (fun x => ∫ y, l.dsKernel y * φ (x * y)) =ᵐ[volume] φ := by
    have h1 := lint_ae hφ hφc hg.isIdempotentKernel_dsKernel.integrable
    rw [← hPe, hP] at h1
    exact h1.symm.trans hφ.coeFn_toLp
  have := (Continuous.ae_eq_iff_eq volume (continuous_integral_dsKernel_mul hg hφ) hφc).1 hae
  exact congrFun this x

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
