import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Function
import TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.FlenstedJensen.CasimirOnPsi

/-!
# The holomorphic Casimir operator on `ψ` and on its integrals over `K` (Mathlib and the compact edition)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Reference`. For a function `Φ` of
a complex matrix and a complex matrix `X`, `hrd X Φ (M) = dΦ(M)(M X)` is the holomorphic right derivative of `Φ` in
the direction `X`, and `hcas Φ = Σ_{a,b} hrd E_ab (hrd E_ba Φ)` is the holomorphic Casimir operator.

* **Calculus** (`hrd_hrd`): at a point `M` where `Φ` is analytic,
  `hrd X (hrd Y Φ) (M) = d²Φ(M)(M X, M Y) + dΦ(M)(M X Y)`, which is bilinear in `(X, Y)`.
* **The Casimir tensor** (`casimir_tensor`): for a bilinear map `β` on matrices and matrices `κ`, `κ'`,
  `Σ_{a,b} β(E_ab κ, E_ba κ') = Σ_{a,b} β(κ' E_ab, κ E_ba)`. Hence (`sum_eq_hcas`)
  `Σ_{a,b} (d²Φ(M κ)(M E_ab κ, M E_ba κ) + dΦ(M κ)(M E_ab E_ba κ)) = hcas Φ (M κ)`: the Casimir operator commutes
  with right translations.
* **The compact edition** (`hcas_dsCoeff`): `hcas ψ (g) = c(λ) ψ(g)` for `g` in `U(diag ε)`, where `ψ = l.dsCoeff`
  and `c(λ) = l.casimirValue`. This is `casimir_dsCoeffSmooth` of the compact edition: its right derivative
  `rightDeriv ε ℂ X` of the restriction of `ψ` to the group is the restriction of `hrd X ψ`
  (`rightDeriv_dsCoeffSmooth`, from `rightDeriv_eq_fderiv`), and the same for the second derivative.
* **Integrals over `K`** (`hcas_psiInt`, `hcas_psiInt_eq`): for a continuous `c` on `K` and
  `Φ(M) = ∫_K ψ(M k) c(k) dk` (`psiInt l c`), on the open set `goodSet l`: `dΦ(M)(Y) = ∫_K dψ(M k)(Y k) c(k) dk`,
  `d²Φ(M)(Z, W) = ∫_K d²ψ(M k)(Z k, W k) c(k) dk` (differentiation under the integral sign, twice), so
  `hcas Φ (M) = ∫_K hcas ψ (M k) c(k) dk`, and `hcas Φ (g) = c(λ) Φ(g)` for `g` in `U(diag ε)`.
-/

noncomputable section

open MeasureTheory ComplexConjugate Matrix Filter Topology Matrix.Norms.L2Operator

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Proofs.DiscreteSeries.Psi

/-! ## The holomorphic right derivative -/

section Calculus

/-- The value of an analytic family of continuous linear maps at an analytic family of vectors is analytic. -/
theorem analyticAt_clm_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] {f : E → F →L[ℂ] G} {g : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => f y (g y)) x :=
  ((ContinuousLinearMap.apply ℂ G).analyticAt_bilinear (g x, f x)).comp₂ hg hf

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The holomorphic right derivative** of `Φ` in the direction `X`: `M ↦ dΦ(M)(M X)`. -/
def hrd (X : Matrix n n ℂ) (Φ : Matrix n n ℂ → ℂ) (M : Matrix n n ℂ) : ℂ := fderiv ℂ Φ M (M * X)

theorem analyticAt_hrd {Φ : Matrix n n ℂ → ℂ} {M : Matrix n n ℂ} (h : AnalyticAt ℂ Φ M) (X : Matrix n n ℂ) :
    AnalyticAt ℂ (hrd X Φ) M :=
  analyticAt_clm_apply h.fderiv (by fun_prop)

/-- **The second holomorphic right derivative**: `hrd X (hrd Y Φ) (M) = d²Φ(M)(M X, M Y) + dΦ(M)(M X Y)`. -/
theorem hrd_hrd {Φ : Matrix n n ℂ → ℂ} {M : Matrix n n ℂ} (h : AnalyticAt ℂ Φ M) (X Y : Matrix n n ℂ) :
    hrd X (hrd Y Φ) M = fderiv ℂ (fderiv ℂ Φ) M (M * X) (M * Y) + fderiv ℂ Φ M (M * X * Y) := by
  have h1 : HasFDerivAt (fderiv ℂ Φ) (fderiv ℂ (fderiv ℂ Φ) M) M := h.fderiv.differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun M : Matrix n n ℂ => M * Y) ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip Y) M :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip Y).hasFDerivAt
  have h3 := h1.clm_apply h2
  show fderiv ℂ (fun M => fderiv ℂ Φ M (M * Y)) M (M * X) = _
  rw [h3.fderiv]
  simp [add_comm]

/-- The second holomorphic right derivative is bilinear in the directions. -/
theorem hrd_smul_hrd_smul {Φ : Matrix n n ℂ → ℂ} {M : Matrix n n ℂ} (h : AnalyticAt ℂ Φ M) (c d : ℂ)
    (X Y : Matrix n n ℂ) : hrd (c • X) (hrd (d • Y) Φ) M = c * d * hrd X (hrd Y Φ) M := by
  rw [hrd_hrd h, hrd_hrd h]
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- **The holomorphic Casimir operator** `Σ_{a,b} hrd E_ab (hrd E_ba Φ)`. -/
def hcas (Φ : Matrix n n ℂ → ℂ) (M : Matrix n n ℂ) : ℂ :=
  ∑ a, ∑ b, hrd (Matrix.single a b 1) (hrd (Matrix.single b a 1) Φ) M

/-! ## The Casimir tensor -/

theorem single_mul_eq_sum (a b : n) (κ : Matrix n n ℂ) :
    Matrix.single a b (1 : ℂ) * κ = ∑ c, κ b c • Matrix.single a c (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : a = i
  · subst hi
    simp
  · simp [hi, Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hi)]

theorem mul_single_eq_sum (a b : n) (κ : Matrix n n ℂ) :
    κ * Matrix.single a b (1 : ℂ) = ∑ c, κ c a • Matrix.single c b (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : b = j
  · subst hj
    simp
  · simp [hj, Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hj)]

omit [DecidableEq n] in
/-- A sum over four indices, with the two pairs of indices exchanged. -/
theorem sum_comm4 {α : Type*} [AddCommMonoid α] (F : n → n → n → n → α) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The Casimir tensor `Σ_{a,b} E_ab ⊗ E_ba`**: for a bilinear map `β` and matrices `κ`, `κ'`,
`Σ_{a,b} β(E_ab κ, E_ba κ') = Σ_{a,b} β(κ' E_ab, κ E_ba)`. -/
theorem casimir_tensor (β : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) (κ κ' : Matrix n n ℂ) :
    ∑ a, ∑ b, β (Matrix.single a b 1 * κ) (Matrix.single b a 1 * κ') =
      ∑ a, ∑ b, β (κ' * Matrix.single a b 1) (κ * Matrix.single b a 1) := by
  simp only [single_mul_eq_sum, mul_single_eq_sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  -- both sides are `Σ κ_bc κ'_ad β(E_ac, E_bd)`
  rw [sum_comm4]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- **The Casimir operator commutes with right translations**:
`Σ_{a,b} (d²Φ(M κ)(M E_ab κ, M E_ba κ) + dΦ(M κ)(M E_ab E_ba κ)) = hcas Φ (M κ)`. -/
theorem sum_eq_hcas {Φ : Matrix n n ℂ → ℂ} {M κ : Matrix n n ℂ} (h : AnalyticAt ℂ Φ (M * κ)) :
    ∑ a, ∑ b, (fderiv ℂ (fderiv ℂ Φ) (M * κ) (M * Matrix.single a b 1 * κ) (M * Matrix.single b a 1 * κ) +
      fderiv ℂ Φ (M * κ) (M * Matrix.single a b 1 * Matrix.single b a 1 * κ)) = hcas Φ (M * κ) := by
  let β₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun P Q => fderiv ℂ (fderiv ℂ Φ) (M * κ) (M * P) (M * Q))
      (fun P P' Q => by simp only [mul_add, map_add, _root_.add_apply])
      (fun c P Q => by simp only [mul_smul_comm, map_smul, _root_.smul_apply])
      (fun P Q Q' => by simp only [mul_add, map_add])
      (fun c P Q => by simp only [mul_smul_comm, map_smul])
  let β₁ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun P Q => fderiv ℂ Φ (M * κ) (M * P * Q))
      (fun P P' Q => by simp only [mul_add, add_mul, map_add])
      (fun c P Q => by simp only [mul_smul_comm, smul_mul_assoc, map_smul])
      (fun P Q Q' => by simp only [mul_add, map_add])
      (fun c P Q => by simp only [mul_smul_comm, map_smul])
  have e₂ := casimir_tensor β₂ κ κ
  have e₁ := casimir_tensor β₁ 1 κ
  simp only [β₂, β₁, LinearMap.mk₂_apply, mul_one, one_mul, ← mul_assoc] at e₂ e₁
  unfold hcas
  simp only [hrd_hrd h, Finset.sum_add_distrib, e₂, e₁]

end Calculus

/-! ## The Casimir eigenvalue of `ψ`, from the compact edition -/

section Psi

variable {n : Type} [Fintype n] {ε : n → ℤˣ} (l : HCParam ε)

/-- The compact edition's right derivative of `ψ` on the group is the holomorphic right derivative. -/
theorem rightDeriv_dsCoeffSmooth (X : Matrix n n ℂ) (g : USign ε) :
    ((rightDeriv ε ℂ).ρ X l.dsCoeffSmooth).1 g = hrd X l.dsCoeff g.1.1 :=
  rightDeriv_eq_fderiv (f := l.dsCoeffSmooth) (F := l.dsCoeff)
    (l.analyticAt_dsCoeff g).differentiableAt.hasFDerivAt (fun _ => rfl) X

/-- The compact edition's second right derivative of `ψ` on the group. -/
theorem rightDeriv_rightDeriv_dsCoeffSmooth (X Y : Matrix n n ℂ) (g : USign ε) :
    ((rightDeriv ε ℂ).ρ X ((rightDeriv ε ℂ).ρ Y l.dsCoeffSmooth)).1 g = hrd X (hrd Y l.dsCoeff) g.1.1 :=
  rightDeriv_eq_fderiv (f := (rightDeriv ε ℂ).ρ Y l.dsCoeffSmooth) (F := hrd Y l.dsCoeff)
    (analyticAt_hrd (l.analyticAt_dsCoeff g) Y).differentiableAt.hasFDerivAt
    (fun g' => (rightDeriv_dsCoeffSmooth l Y g').symm) X

/-- **The Casimir eigenvalue of `ψ`** (`casimir_dsCoeffSmooth` of the compact edition): `hcas ψ (g) = c(λ) ψ(g)`
for `g` in `U(diag ε)`. -/
theorem hcas_dsCoeff {h : ℝ} [hg : l.HasGap h] (g : USign ε) :
    hcas l.dsCoeff g.1.1 = (l.casimirValue : ℂ) * l.dsCoeff g.1.1 := by
  have key := congrArg (fun f : SmoothU ε ℂ => f.1 g) (casimir_dsCoeffSmooth (l := l))
  have hfilt : ∀ x : n, (Finset.univ.filter fun y => (1 : n → ℤˣ) x = (1 : n → ℤˣ) y) = Finset.univ :=
    fun x => Finset.filter_true_of_mem fun y _ => rfl
  simp only [GlModule.casimirK, GlModule.casimir, hfilt, LinearMap.sum_apply, Module.End.mul_apply,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at key
  simp only [GlModule.E, rightDeriv_rightDeriv_dsCoeffSmooth] at key
  exact key

/-! ## Integrals over `K` -/

theorem fderiv_psiInt {c : maxCompactU ε → ℂ} (hc : Continuous c) {M : Matrix n n ℂ} (hM : M ∈ goodSet l)
    (Y : Matrix n n ℂ) :
    fderiv ℂ (psiInt l c) M Y = ∫ k, fderiv ℂ l.dsCoeff (M * kmat k) (Y * kmat k) * c k ∂haarK ε := by
  obtain ⟨D, hD, hDY⟩ := hasFDerivAt_psiInt l hc hM
  rw [hD.fderiv, hDY]

variable {l}

theorem continuous_fderiv_fderiv_comp {M : Matrix n n ℂ} (hM : M ∈ goodSet l) (Z W : Matrix n n ℂ) :
    Continuous fun k : maxCompactU ε =>
      fderiv ℂ (fderiv ℂ l.dsCoeff) (M * kmat k) (Z * kmat k) (W * kmat k) := by
  have h1 : Continuous fun k : maxCompactU ε => fderiv ℂ (fderiv ℂ l.dsCoeff) (M * kmat k) := by
    rw [continuous_iff_continuousAt]
    intro k
    exact ContinuousAt.comp (g := fderiv ℂ (fderiv ℂ l.dsCoeff)) (f := fun k : maxCompactU ε => M * kmat k)
      (hM k).fderiv.fderiv.continuousAt
      (by fun_prop : Continuous fun k : maxCompactU ε => M * kmat k).continuousAt
  exact (h1.clm_apply (by fun_prop)).clm_apply (by fun_prop)

variable (l)

/-- **The second derivative of `M ↦ ∫_K ψ(M k) c(k) dk`** on the good set. -/
theorem fderiv_fderiv_psiInt {c : maxCompactU ε → ℂ} (hc : Continuous c) {M : Matrix n n ℂ} (hM : M ∈ goodSet l)
    (Z W : Matrix n n ℂ) :
    fderiv ℂ (fderiv ℂ (psiInt l c)) M Z W =
      ∫ k, fderiv ℂ (fderiv ℂ l.dsCoeff) (M * kmat k) (Z * kmat k) (W * kmat k) * c k ∂haarK ε := by
  have hΦ : AnalyticAt ℂ (psiInt l c) M := analyticAt_psiInt l hc hM
  have h1 : HasFDerivAt (fderiv ℂ (psiInt l c)) (fderiv ℂ (fderiv ℂ (psiInt l c)) M) M :=
    hΦ.fderiv.differentiableAt.hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const W M)
  have e1 : fderiv ℂ (fderiv ℂ (psiInt l c)) M Z W = fderiv ℂ (fun x => fderiv ℂ (psiInt l c) x W) M Z := by
    rw [h2.fderiv]
    simp
  have e2 : (fun x => fderiv ℂ (psiInt l c) x W) =ᶠ[𝓝 M]
      fun x => ∫ k, fderiv ℂ l.dsCoeff (x * kmat k) (W * kmat k) * c k ∂haarK ε :=
    Filter.eventually_of_mem ((isOpen_goodSet l).mem_nhds hM) fun x hx => fderiv_psiInt l hc hx W
  rw [e1, e2.fderiv_eq]
  have hι : Continuous fun k : maxCompactU ε => (kmat k, c k) := by fun_prop
  obtain ⟨D, hD, hDY⟩ := hasFDerivAt_integral_family (haarK ε) hι
    (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => fderiv ℂ l.dsCoeff (q.1 * q.2.1) (W * q.2.1) * q.2.2)
    (p := M) (fun k => by
      have h1 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1) (M, (kmat k, c k)) := by
        fun_prop
      have h2 : AnalyticAt ℂ (fderiv ℂ l.dsCoeff) ((fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1)
          (M, (kmat k, c k))) := (hM k).fderiv
      have h3 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => fderiv ℂ l.dsCoeff (q.1 * q.2.1))
          (M, (kmat k, c k)) :=
        AnalyticAt.comp (g := fderiv ℂ l.dsCoeff) (f := fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1)
          h2 h1
      have h4 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => W * q.2.1) (M, (kmat k, c k)) := by
        fun_prop
      have h5 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.2.2) (M, (kmat k, c k)) := by
        fun_prop
      exact (analyticAt_clm_apply h3 h4).mul h5)
  rw [hD.fderiv, hDY]
  congr 1
  funext k
  have h3 : HasFDerivAt (fun x : Matrix n n ℂ => x * kmat k)
      ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (kmat k)) M :=
    (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (kmat k) |>.hasFDerivAt
  have h4 : HasFDerivAt (fderiv ℂ l.dsCoeff) (fderiv ℂ (fderiv ℂ l.dsCoeff) (M * kmat k)) (M * kmat k) :=
    (hM k).fderiv.differentiableAt.hasFDerivAt
  have h5 := ((h4.comp M h3).clm_apply (hasFDerivAt_const (W * kmat k) M)).mul_const (c k)
  show fderiv ℂ (fun x => (fderiv ℂ l.dsCoeff ∘ fun x => x * kmat k) x (W * kmat k) * c k) M Z = _
  rw [h5.fderiv]
  simp [mul_comm]

/-- **The second holomorphic right derivative of `M ↦ ∫_K ψ(M k) c(k) dk`** on the good set. -/
theorem hrd_hrd_psiInt {c : maxCompactU ε → ℂ} (hc : Continuous c) {M : Matrix n n ℂ} (hM : M ∈ goodSet l)
    (X Y : Matrix n n ℂ) :
    hrd X (hrd Y (psiInt l c)) M =
      ∫ k, (fderiv ℂ (fderiv ℂ l.dsCoeff) (M * kmat k) (M * X * kmat k) (M * Y * kmat k) +
        fderiv ℂ l.dsCoeff (M * kmat k) (M * X * Y * kmat k)) * c k ∂haarK ε := by
  have i1 : Integrable (fun k : maxCompactU ε =>
      fderiv ℂ (fderiv ℂ l.dsCoeff) (M * kmat k) (M * X * kmat k) (M * Y * kmat k) * c k) (haarK ε) :=
    integrable_on_K ((continuous_fderiv_fderiv_comp hM _ _).mul hc)
  have i2 : Integrable (fun k : maxCompactU ε => fderiv ℂ l.dsCoeff (M * kmat k) (M * X * Y * kmat k) * c k)
      (haarK ε) := integrable_on_K ((continuous_fderiv_comp hM _).mul hc)
  rw [hrd_hrd (analyticAt_psiInt l hc hM), fderiv_fderiv_psiInt l hc hM, fderiv_psiInt l hc hM,
    ← integral_add i1 i2]
  simp only [add_mul]

/-- **The Casimir operator under the integral over `K`**: `hcas Φ (M) = ∫_K hcas ψ (M k) c(k) dk` for
`Φ(M) = ∫_K ψ(M k) c(k) dk`, on the good set. -/
theorem hcas_psiInt {c : maxCompactU ε → ℂ} (hc : Continuous c) {M : Matrix n n ℂ} (hM : M ∈ goodSet l) :
    hcas (psiInt l c) M = ∫ k, hcas l.dsCoeff (M * kmat k) * c k ∂haarK ε := by
  have hint : ∀ X Y : Matrix n n ℂ, Integrable (fun k : maxCompactU ε =>
      (fderiv ℂ (fderiv ℂ l.dsCoeff) (M * kmat k) (M * X * kmat k) (M * Y * kmat k) +
        fderiv ℂ l.dsCoeff (M * kmat k) (M * X * Y * kmat k)) * c k) (haarK ε) := fun X Y =>
    integrable_on_K (((continuous_fderiv_fderiv_comp hM _ _).add (continuous_fderiv_comp hM _)).mul hc)
  unfold hcas
  simp only [hrd_hrd_psiInt l hc hM]
  rw [Finset.sum_congr rfl fun a _ => (integral_finsetSum Finset.univ fun b _ =>
      hint (Matrix.single a b 1) (Matrix.single b a 1)).symm,
    ← integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ =>
      hint (Matrix.single a b 1) (Matrix.single b a 1)]
  congr 1
  funext k
  have e := sum_eq_hcas (hM k)
  unfold hcas at e
  rw [← e]
  simp only [Finset.sum_mul]

/-- **The Casimir eigenvalue of `M ↦ ∫_K ψ(M k) c(k) dk`** at the points of `U(diag ε)`. -/
theorem hcas_psiInt_eq {h : ℝ} [hg : l.HasGap h] {c : maxCompactU ε → ℂ} (hc : Continuous c) (g : USign ε) :
    hcas (psiInt l c) g.1.1 = (l.casimirValue : ℂ) * psiInt l c g.1.1 := by
  rw [hcas_psiInt l hc (mem_goodSet l g)]
  have e : ∀ k : maxCompactU ε, hcas l.dsCoeff (g.1.1 * kmat k) * c k =
      (l.casimirValue : ℂ) * (l.dsCoeff (g.1.1 * kmat k) * c k) := fun k => by
    rw [← coe_mul_kmat g k, hcas_dsCoeff l (g * k.1), mul_assoc]
  simp only [e]
  rw [integral_const_mul]
  rfl

end Psi

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
