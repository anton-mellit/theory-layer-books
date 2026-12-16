import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Highest
import TheoryLayer.Proofs.DiscreteSeries.KernelMath

/-!
# The coefficient of a covariant function is right `K`-highest (compact edition)

Untrusted proof code. A helper of `TheoryLayer.Proofs.DiscreteSeries.Rigidity`; it uses only Mathlib, the imported
compact edition and the Mathlib-only helper `KernelMath.lean`. Let `L = 2λ` have a gap, `Λ = L.lowestKType`, `τ` a
representation of `K` by matrices with scalar commutant (`IsKRep`) and `w`, `ℓ` with `ℓ(τ(k) w) = m_Λ(k)`
(`IsCoef`).

* **The coefficients of `τ`** (`exists_coef_deriv`). For `u` a vector and `Y` block diagonal in the Lie algebra, the
  function `t ↦ ℓ(τ(exp(t Y))⁻¹ u)` is differentiable at `0`. For `u = τ(k') w` it is `t ↦ m_Λ(exp(−t Y) k')`, with
  derivative `dm_Λ(k')(−Y k')`, `dm_Λ` the complex derivative of the holomorphic function `m_Λ`; a general `u` is a
  finite combination of the `τ(k) w` (`exists_span`). For `ε_a = ε_b` and `L_a ≤ L_b`, `E_ab = Y₁ + i Y₂` with
  `Y₁`, `Y₂` block diagonal, and the two derivatives combine to `−dm_Λ(k')(E_ab k') = −δ_ab Λ_a m_Λ(k')`: indeed
  `m_Λ((1 + s E_ab) x) = (1 + s δ_ab)^{Λ_a} m_Λ(x)`, as `1 + s E_ab` is upper triangular for the order `L` and block
  diagonal (`fderiv_eq_of_borel_equivariant`, `IsKDominant.weightMinors_oppBorel_mul`).
* **Right `K`-highest** (`hasRD_coef_E`). If `F` is covariant, `τ(k) F(g k) = F(g)`, and `D` are the complexified
  right derivatives of `φ = ℓ(F)` (`HasRD`), then `D_ab = −δ_ab Λ_a φ` for `ε_a = ε_b`, `L_a ≤ L_b`: so `φ` is right
  `K`-highest of weight `−Λ = (−L).lowestKType` for the parameter `−L`.
-/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
open TheoryLayer.Proofs.DiscreteSeries.KernelMath
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat)

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

set_option linter.unusedSectionVars false

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-! ## One-parameter subgroups of `K` -/

/-- `exp(t Y)` as an element of `K`, for `Y` block diagonal. -/
def kexp {Y : unitaryLie (signMatrix ε)} (hY : IsBlockDiagS ε Y.1) (t : ℝ) : maxCompactU ε :=
  ⟨expU (t • Y), expU_mem_maxCompactU hY t⟩

theorem kexp_inv {Y : unitaryLie (signMatrix ε)} (hY : IsBlockDiagS ε Y.1) (t : ℝ) :
    (kexp hY t)⁻¹ = kexp hY (-t) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  apply Subtype.ext
  show (expU ((-t) • Y) : USign ε) * expU (t • Y) = 1
  rw [← expU_add, neg_add_cancel, zero_smul, expU_zero]

theorem kmat_kexp_mul {Y : unitaryLie (signMatrix ε)} (hY : IsBlockDiagS ε Y.1) (t : ℝ) (k : maxCompactU ε) :
    kmat (kexp hY t * k) = NormedSpace.exp (t • Y.1) * kmat k := by
  show ((expU (t • Y) : USign ε) * (k : USign ε) : USign ε).1.1 = _
  simp only [Subgroup.coe_mul, Units.val_mul, val_expU_coe, Submodule.coe_smul]

/-! ## The derivative of the coefficients -/

section Coef

variable {V : Type} [Fintype V] [DecidableEq V] {L : HCParam ε} {h : ℝ} (hg : L.HasGap h)
  {τ : maxCompactU ε → Matrix V V ℂ} (hτ : IsKRep τ) {w ℓ : V → ℂ} (hcoef : IsCoef L τ w ℓ)

theorem det_kmat_ne_zero (k : maxCompactU ε) : (kmat k).det ≠ 0 :=
  (k.1.1.isUnit.map Matrix.detMonoidHom).ne_zero

/-- The complex derivative of `m_Λ` at an invertible matrix. -/
theorem hasFDerivAt_weightMinors (Λ : n → ℤ) {x : Matrix n n ℂ} (hx : x.det ≠ 0) :
    HasFDerivAt (weightMinors Λ) (fderiv ℂ (weightMinors Λ) x) x :=
  (analyticAt_weightMinors (w := Λ) hx).differentiableAt.hasFDerivAt

include hτ hcoef in
/-- **The derivative of `t ↦ ℓ(τ(exp(t Y))⁻¹ τ(k') w) = m_Λ(exp(−t Y) k')`.** -/
theorem hasDerivAt_coef {Y : unitaryLie (signMatrix ε)} (hY : IsBlockDiagS ε Y.1) (k' : maxCompactU ε) :
    HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (τ (kexp hY t)⁻¹ *ᵥ (τ k' *ᵥ w)))
      (fderiv ℂ (weightMinors L.lowestKType) (kmat k') (-(Y.1 * kmat k'))) 0 := by
  have e : ∀ t : ℝ, ℓ ⬝ᵥ (τ (kexp hY t)⁻¹ *ᵥ (τ k' *ᵥ w)) =
      weightMinors L.lowestKType (NormedSpace.exp ((-t) • Y.1) * kmat k') := by
    intro t
    rw [mulVec_mulVec, ← hτ.map_mul, hcoef, kexp_inv, kmat_kexp_mul]
  simp only [e]
  have hc : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • Y.1) * kmat k') (-(Y.1 * kmat k')) 0 := by
    have h1 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) Y.1 (-0 : ℝ)).scomp (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ))).mul_const (kmat k')
    simp only [Function.comp_def, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, neg_one_smul,
      Matrix.neg_mul] at h1
    exact h1
  have hF := (hasFDerivAt_weightMinors L.lowestKType (det_kmat_ne_zero k')).restrictScalars ℝ
  exact hF.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)

include hg in
/-- **The derivative of `m_Λ` in the direction `E_ab x`**, for `ε_a = ε_b` and `L_a ≤ L_b`. -/
theorem fderiv_weightMinors_single {x : Matrix n n ℂ} (hx : x.det ≠ 0) {a b : n} (hab : ε a = ε b)
    (hL : L a ≤ L b) :
    fderiv ℂ (weightMinors L.lowestKType) x (Matrix.single a b 1 * x) =
      (if a = b then (L.lowestKType a : ℂ) else 0) * weightMinors L.lowestKType x := by
  have hw : IsKDominant ε (-L) L.lowestKType := hg.isKDominant_lowestKType
  have ho : (-L).Injective := hg.neg.1
  refine fderiv_eq_of_borel_equivariant ε (hasFDerivAt_weightMinors _ hx) (o := -L) (i := a) (j := b)
    (by simpa using hL) hab (fun c => c * x) (Eventually.of_forall fun y c hc hB hy => ?_) ?_
  · rw [hy]
    exact hw.weightMinors_oppBorel_mul ho hx hc hB
  · intro t
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

include hg hτ hcoef in
/-- **The coefficients of `τ` are right `K`-highest**: for `ε_a = ε_b`, `L_a ≤ L_b`, `E_ab = Y₁ + i Y₂`, the
derivatives `d₁`, `d₂` of `t ↦ ℓ(τ(exp(t Y_i))⁻¹ u)` satisfy `d₁ + i d₂ = −δ_ab Λ_a ℓ(u)`. -/
theorem exists_coef_deriv (u : V → ℂ) {a b : n} (hab : ε a = ε b) (hL : L a ≤ L b) :
    ∃ d₁ d₂ : ℂ,
      HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (τ (kexp (isBlockDiagS_unitaryLiePart (isBlockDiagS_single hab)) t)⁻¹ *ᵥ u))
        d₁ 0 ∧
      HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (τ (kexp (isBlockDiagS_unitaryLiePart
        (isBlockDiagS_smul (isBlockDiagS_single hab) (-Complex.I))) t)⁻¹ *ᵥ u)) d₂ 0 ∧
      d₁ + Complex.I * d₂ = -((if a = b then (L.lowestKType a : ℂ) else 0) * (ℓ ⬝ᵥ u)) := by
  obtain ⟨c, hc⟩ := exists_span hτ hcoef u
  set Y₁ := unitaryLiePart ε (Matrix.single a b 1)
  set Y₂ := unitaryLiePart ε (-Complex.I • Matrix.single a b 1)
  set dm := fun k : maxCompactU ε => fderiv ℂ (weightMinors L.lowestKType) (kmat k)
  have hsum : ∀ (Y : unitaryLie (signMatrix ε)) (hY : IsBlockDiagS ε Y.1),
      HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (τ (kexp hY t)⁻¹ *ᵥ u))
        (∑ k ∈ c.support, c k * dm k (-(Y.1 * kmat k))) 0 := by
    intro Y hY
    have e : ∀ t : ℝ, ℓ ⬝ᵥ (τ (kexp hY t)⁻¹ *ᵥ u) =
        ∑ k ∈ c.support, c k * (ℓ ⬝ᵥ (τ (kexp hY t)⁻¹ *ᵥ (τ k *ᵥ w))) := by
      intro t
      rw [← hc, Finsupp.sum, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    simp only [e]
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_coef hτ hcoef hY k).const_mul (c k)
  refine ⟨_, _, hsum Y₁ _, hsum Y₂ _, ?_⟩
  -- combine the two directions
  have hE : Matrix.single a b (1 : ℂ) = Y₁.1 + Complex.I • Y₂.1 := eq_unitaryLiePart_add_I_smul ε _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hu : ℓ ⬝ᵥ u = ∑ k ∈ c.support, c k * weightMinors L.lowestKType (kmat k) := by
    rw [← hc, Finsupp.sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, hcoef]
  rw [hu, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : dm k (-(Y₁.1 * kmat k)) + Complex.I * dm k (-(Y₂.1 * kmat k)) =
      -dm k (Matrix.single a b 1 * kmat k) := by
    rw [hE, Matrix.add_mul, Matrix.smul_mul, map_add, map_smul, map_neg, map_neg, smul_eq_mul]
    ring
  rw [mul_left_comm Complex.I, ← mul_add, h1, fderiv_weightMinors_single hg (det_kmat_ne_zero k) hab hL]
  ring

end Coef

/-! ## Covariant functions -/

section Cov

variable {V : Type} [Fintype V] [DecidableEq V] {L : HCParam ε} {h : ℝ} (hg : L.HasGap h)
  {τ : maxCompactU ε → Matrix V V ℂ} (hτ : IsKRep τ) {w ℓ : V → ℂ} (hcoef : IsCoef L τ w ℓ)

include hg hτ hcoef in
/-- **The coefficient of a covariant function is right `K`-highest**: if `τ(k) F(g k) = F(g)` and `D` are the
complexified right derivatives of `φ = ℓ(F)`, then `D_ab = −δ_ab Λ_a φ` for `ε_a = ε_b`, `L_a ≤ L_b`. -/
theorem hasRD_coef_E {F : USign ε → V → ℂ} (hcov : ∀ (g : USign ε) (k : maxCompactU ε), τ k *ᵥ F (g * k) = F g)
    {D : n → n → USign ε → ℂ} (hD : HasRD (fun g => ℓ ⬝ᵥ F g) D) {a b : n} (hab : ε a = ε b) (hL : L a ≤ L b)
    (g : USign ε) : D a b g = -((if a = b then (L.lowestKType a : ℂ) else 0) * (ℓ ⬝ᵥ F g)) := by
  obtain ⟨d₁, d₂, h₁, h₂, hd⟩ := exists_coef_deriv hg hτ hcoef (F g) hab hL
  have hmul : ∀ k : maxCompactU ε, F (g * k) = τ k⁻¹ *ᵥ F g := fun k => by
    rw [← hcov g k, mulVec_mulVec, hτ.inv_mul, one_mulVec]
  have hder : ∀ (Y : unitaryLie (signMatrix ε)) (hY : IsBlockDiagS ε Y.1) (d : ℂ),
      HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (τ (kexp hY t)⁻¹ *ᵥ F g)) d 0 → ∑ c, ∑ e, Y.1 c e * D c e g = d := by
    intro Y hY d hd'
    refine (hD.2 Y g).unique (hd'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    show ℓ ⬝ᵥ F (g * (kexp hY t : USign ε)) = _
    rw [hmul]
  have e1 := hder _ _ d₁ h₁
  have e2 := hder _ _ d₂ h₂
  rw [← sum_single a b (fun c e => D c e g), sum_unitaryLiePart, e1, e2, hd]

end Cov

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
