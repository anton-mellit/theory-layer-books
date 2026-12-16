import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Function
import TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.Rigidity.KernelFixes

/-!
# The kernel of the lowest `K`-type (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Kernel`. On the compact edition's `G = U(diag ε)`
(Haar measure `volume`) with `K = U(diag ε) ∩ U(n)` (`haarK`), `ψ = ψ_λ` (`HCParam.dsCoeff`), a continuous representation
`τ` of `K` by matrices whose commutant is the scalars (`IsKRep`), and vectors `w`, `ℓ` with `ℓ(τ(k) w) = m_Λ(k)`
(`IsCoef`, `m_Λ` the product of principal minors of the lowest `K`-type `Λ`):

* `IsKRep.kavg`: `∫_K ℓ(τ(k)⁻¹ v) τ(k) u dk = (ℓ(u) / dim) v` (Schur's lemma and the trace); hence `τ(k) w` span
  (`exists_span`), and `scalar_of_irred` is Schur's lemma for an irreducible family of matrices.
* `f_w(g) = ∫_K conj(ψ(g k)) τ(k) w dk` (`fw`) and `G(g) v = ∫_K ℓ(τ(k) v) f_w(k g) dk` (`Gvec`, matrix `Gfun`):
  covariant on both sides (`Gvec_left`, `Gvec_right`), `G(1) = s` with `s = c_Λ / dim` (`Gvec_one'`), and
  `G(g) w = c_Λ f_w(g)` (`Gvec_w`, by the `K`-projection identity of `ψ` of the compact edition); every column of `G` is
  a finite combination of left translates of `f_w` (`Gvec_column`).
* **The reproducing formula** (`integral_Gvec`): for `F` continuous, square integrable, covariant and with
  `ℓ`-coefficient fixed by the projector `e_{−λ} = deg ψ_λ` (`IsGood`),
  `∫ G(y⁻¹ x) F(y) dy = deg⁻¹ (ℓ(w)/dim) F(x)`: the `K`-integral of `G` collapses by right invariance, the projector
  identity gives `deg⁻¹ ℓ(F(x k))`, and `IsKRep.kavg` finishes.
* **Uniqueness** (`eq_zero_of_good`, `eq_zero_of_good'`): a matrix function `D` with `IsGood` columns (and left
  translates), covariant on the left, with `D(1) = 0`, vanishes. `Θ(z) = ℓ(D(z) w)` is fixed by the projector and
  highest on the left (`proj_w`), so `Θ(h) = deg ψ(h⁻¹) ∫ Θ ψ` (`integral_mul_psi`, a square-integrable version of
  `integral_mul_dsCoeff_translate` of the compact edition); `Θ(1) = 0` gives `Θ = 0`, and `IsKRep.kavg` gives `D = 0`.
-/

noncomputable section

open MeasureTheory ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace TheoryLayer.Proofs.DiscreteSeries.KernelMath

open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat)

set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

/-! ## Vector-valued integrals over a finite index set -/

section Vec

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {V : Type} [Fintype V]

theorem integral_apply' {f : X → V → ℂ} (hf : Integrable f μ) (i : V) : (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ := by
  have e := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : V => ℂ) i).integral_comp_comm hf
  simpa using e.symm

theorem integral_mulVec' {W : Type} [Fintype W] (M : Matrix W V ℂ) {f : X → V → ℂ} (hf : Integrable f μ) :
    ∫ x, M *ᵥ f x ∂μ = M *ᵥ ∫ x, f x ∂μ := by
  have e := (Matrix.mulVecLin M).toContinuousLinearMap.integral_comp_comm hf
  simpa using e

/-- `v ↦ ℓ ⬝ v` as a continuous linear map. -/
def dotCLM (ℓ : V → ℂ) : (V → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ℓ ⬝ᵥ v
      map_add' := fun x y => dotProduct_add ℓ x y
      map_smul' := fun c x => by simp [dotProduct_smul] }

theorem integral_dotProduct' (ℓ : V → ℂ) {f : X → V → ℂ} (hf : Integrable f μ) :
    ∫ x, ℓ ⬝ᵥ f x ∂μ = ℓ ⬝ᵥ ∫ x, f x ∂μ := by
  have e := (dotCLM ℓ).integral_comp_comm hf
  simpa [dotCLM] using e

end Vec

/-! ## Representations of `K` with scalar commutant -/

section KRep

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Type} [Fintype V] [DecidableEq V]

/-- **A continuous representation of `K` by matrices whose commutant is the scalars** (Schur's lemma). -/
structure IsKRep (τ : maxCompactU ε → Matrix V V ℂ) : Prop where
  continuous : Continuous τ
  map_one : τ 1 = 1
  map_mul : ∀ a b, τ (a * b) = τ a * τ b
  schur : ∀ M : Matrix V V ℂ, (∀ k, M * τ k = τ k * M) → ∃ c : ℂ, M = c • (1 : Matrix V V ℂ)

variable {τ : maxCompactU ε → Matrix V V ℂ} (hτ : IsKRep τ)
include hτ

theorem IsKRep.inv_mul (k : maxCompactU ε) : τ k⁻¹ * τ k = 1 := by
  rw [← hτ.map_mul, inv_mul_cancel, hτ.map_one]

theorem IsKRep.mul_inv (k : maxCompactU ε) : τ k * τ k⁻¹ = 1 := by
  rw [← hτ.map_mul, mul_inv_cancel, hτ.map_one]

omit hτ in
theorem integrableK {E : Type} [NormedAddCommGroup E] (f : maxCompactU ε → E) (hf : Continuous f) :
    Integrable f (haarK ε) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The `K`-average of a rank one matrix is a scalar**: `∫_K ℓ(τ(k)⁻¹ v) τ(k) u dk = (ℓ(u) / dim) v`. -/
theorem IsKRep.kavg (ℓ u v : V → ℂ) :
    ∫ k, (ℓ ⬝ᵥ (τ k⁻¹ *ᵥ v)) • (τ k *ᵥ u) ∂haarK ε = ((ℓ ⬝ᵥ u) / Fintype.card V) • v := by
  have hc : Continuous τ := hτ.continuous
  have hint : ∀ v : V → ℂ, Integrable (fun k => (ℓ ⬝ᵥ (τ k⁻¹ *ᵥ v)) • (τ k *ᵥ u)) (haarK ε) := fun v =>
    integrableK _ (by fun_prop)
  -- the matrix of the average
  let P : Matrix V V ℂ := Matrix.of fun i j => ∫ k, (ℓ ⬝ᵥ (τ k⁻¹ *ᵥ Pi.single j 1)) * (τ k *ᵥ u) i ∂haarK ε
  have hsum : ∀ v : V → ℂ, v = ∑ j, v j • Pi.single j (1 : ℂ) := fun v => by
    funext x; simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ (k : maxCompactU ε) (v : V → ℂ),
      ℓ ⬝ᵥ (τ k⁻¹ *ᵥ v) = ∑ j, (ℓ ⬝ᵥ (τ k⁻¹ *ᵥ Pi.single j 1)) * v j := by
    intro k v
    conv_lhs => rw [hsum v]
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have hP : ∀ v, P *ᵥ v = ∫ k, (ℓ ⬝ᵥ (τ k⁻¹ *ᵥ v)) • (τ k *ᵥ u) ∂haarK ε := by
    intro v
    funext i
    rw [integral_apply' (hint v)]
    have e1 : (P *ᵥ v) i = ∑ j, (∫ k, (ℓ ⬝ᵥ (τ k⁻¹ *ᵥ Pi.single j 1)) * (τ k *ᵥ u) i ∂haarK ε) * v j := rfl
    rw [e1]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun j _ => integrableK _ (by fun_prop))]
    congr 1
    funext k
    rw [Pi.smul_apply, smul_eq_mul, key k v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- `P` commutes with `τ`
  have hcomm : ∀ k₀, P * τ k₀ = τ k₀ * P := by
    intro k₀
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP, hP, ← integral_mulVec' _ (hint _)]
    rw [← integral_mul_left_eq_self _ k₀]
    congr 1
    funext k
    rw [mulVec_smul, mulVec_mulVec, ← hτ.map_mul, mulVec_mulVec, ← hτ.map_mul, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel, mul_one]
  obtain ⟨c, hc⟩ := hτ.schur P hcomm
  -- the trace
  have htr : P.trace = ℓ ⬝ᵥ u := by
    simp only [Matrix.trace, Matrix.diag, P, of_apply]
    rw [← integral_finsetSum _ (fun j _ => integrableK _ (by fun_prop))]
    have e : ∀ k : maxCompactU ε, ∑ j, (ℓ ⬝ᵥ (τ k⁻¹ *ᵥ Pi.single j 1)) * (τ k *ᵥ u) j = ℓ ⬝ᵥ u := by
      intro k
      rw [← key k (τ k *ᵥ u), mulVec_mulVec, hτ.inv_mul, one_mulVec]
    simp_rw [e]
    simp
  rw [← hP, hc]
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    exact Subsingleton.elim _ _
  · have htr' : c * Fintype.card V = ℓ ⬝ᵥ u := by
      rw [← htr, hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    rw [smul_mulVec, one_mulVec, ← htr']
    field_simp

/-- `ℓ(τ(k) u) = 0` for all `k` forces `u = 0`, if `ℓ(w) ≠ 0` for some `w`. -/
theorem IsKRep.eq_zero_of_dot {ℓ w : V → ℂ} (hℓw : ℓ ⬝ᵥ w ≠ 0) {u : V → ℂ} (h : ∀ k, ℓ ⬝ᵥ (τ k *ᵥ u) = 0) :
    u = 0 := by
  have e := hτ.kavg ℓ w u
  simp only [h, zero_smul, integral_zero] at e
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    exact Subsingleton.elim _ _
  · have hc : (ℓ ⬝ᵥ w) / (Fintype.card V : ℂ) ≠ 0 := div_ne_zero hℓw (by exact_mod_cast hV)
    exact (smul_eq_zero.1 e.symm).resolve_left hc

/-- `β(τ(k) w) = 0` for all `k` forces `β = 0`, if `ℓ(w) ≠ 0` for some `ℓ`. -/
theorem IsKRep.eq_zero_of_dot' {ℓ w : V → ℂ} (hℓw : ℓ ⬝ᵥ w ≠ 0) {β : V → ℂ} (h : ∀ k, β ⬝ᵥ (τ k *ᵥ w) = 0) :
    β = 0 := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    exact Subsingleton.elim _ _
  have hc : (ℓ ⬝ᵥ w) / (Fintype.card V : ℂ) ≠ 0 := div_ne_zero hℓw (by exact_mod_cast hV)
  funext j
  have e := congrArg (fun x => β ⬝ᵥ x) (hτ.kavg ℓ w (Pi.single j 1))
  rw [← integral_dotProduct' β (integrableK _ (by have := hτ.continuous; fun_prop))] at e
  simp only [dotProduct_smul, h, smul_eq_mul, mul_zero, integral_zero] at e
  have := (mul_eq_zero.1 e.symm).resolve_left hc
  simpa [dotProduct, Pi.single_apply] using this

end KRep

/-! ## The function `Gfun` -/

section Gfun

variable {n : Type} [Fintype n] {ε : n → ℤˣ} (l : HCParam ε) {V : Type} [Fintype V] [DecidableEq V]
  (τ : maxCompactU ε → Matrix V V ℂ) (w ℓ : V → ℂ)

/-- `ψ` on `G`. -/
abbrev psi (g : USign ε) : ℂ := l.dsCoeff g

theorem continuous_psi : Continuous (psi l) := by
  have := (continuous_dsKernel (l := l))
  unfold psi
  fun_prop

/-- `f_w(g) = ∫_K conj(ψ(g k)) τ(k) w dk`. -/
def fw (g : USign ε) : V → ℂ := ∫ k, conj (psi l (g * k)) • (τ k *ᵥ w) ∂haarK ε

/-- `G(g) v = ∫_K ℓ(τ(k) v) f_w(k g) dk = ∫_K ∫_K ℓ(τ(k₁) v) conj(ψ(k₁ g k₂)) τ(k₂) w dk₂ dk₁`. -/
def Gvec (g : USign ε) (v : V → ℂ) : V → ℂ := ∫ k, (ℓ ⬝ᵥ (τ k *ᵥ v)) • fw l τ w (k * g) ∂haarK ε

/-- `W = ∫_K conj(ψ(k)) τ(k) w dk`. -/
def Wvec : V → ℂ := ∫ k, conj (psi l (k : USign ε)) • (τ k *ᵥ w) ∂haarK ε

/-- The matrix of `Gvec`. -/
def Gfun (g : USign ε) : Matrix V V ℂ := Matrix.of fun i j => Gvec l τ w ℓ g (Pi.single j 1) i

/-- **The coefficient**: `ℓ(τ(k) w) = m_Λ(k)`. -/
def IsCoef : Prop := ∀ k : maxCompactU ε, ℓ ⬝ᵥ (τ k *ᵥ w) = weightMinors l.lowestKType (kmat k)

variable {τ} (hτ : IsKRep τ)
include hτ

theorem continuous_fw_param : Continuous (Function.uncurry fun (g : USign ε) (k : maxCompactU ε) =>
    conj (psi l (g * k)) • (τ k *ᵥ w)) := by
  have := continuous_psi l
  have := hτ.continuous
  unfold Function.uncurry
  fun_prop

theorem continuous_fw : Continuous (fw l τ w) := by
  have h := continuous_fw_param l w hτ
  have := continuous_parametric_integral_of_continuous (μ := haarK ε) h (isCompact_univ (X := maxCompactU ε))
  simp only [Measure.restrict_univ] at this
  exact this

theorem continuous_Gvec_param (v : V → ℂ) : Continuous (Function.uncurry fun (g : USign ε) (k : maxCompactU ε) =>
    (ℓ ⬝ᵥ (τ k *ᵥ v)) • fw l τ w (k * g)) := by
  have hfw := continuous_fw l w hτ
  have hc := hτ.continuous
  have h1 : Continuous fun q : USign ε × maxCompactU ε => ℓ ⬝ᵥ (τ q.2 *ᵥ v) :=
    continuous_const.dotProduct ((hc.comp continuous_snd).matrix_mulVec continuous_const)
  have h2 : Continuous fun q : USign ε × maxCompactU ε => fw l τ w (q.2 * q.1) :=
    hfw.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
  exact h1.smul h2

theorem continuous_Gvec_integrand (v : V → ℂ) (g : USign ε) :
    Continuous fun k : maxCompactU ε => (ℓ ⬝ᵥ (τ k *ᵥ v)) • fw l τ w (k * g) := by
  have h := (continuous_Gvec_param l w ℓ hτ v).comp
    (Continuous.prodMk (continuous_const (y := g)) (continuous_id (X := maxCompactU ε)))
  exact h

theorem continuous_Gvec (v : V → ℂ) : Continuous fun g => Gvec l τ w ℓ g v := by
  have h := continuous_Gvec_param l w ℓ hτ v
  have := continuous_parametric_integral_of_continuous (μ := haarK ε) h (isCompact_univ (X := maxCompactU ε))
  simp only [Measure.restrict_univ] at this
  exact this

theorem Gvec_add (g : USign ε) (v v' : V → ℂ) : Gvec l τ w ℓ g (v + v') = Gvec l τ w ℓ g v + Gvec l τ w ℓ g v' := by
  unfold Gvec
  rw [← integral_add (integrableK _ (continuous_Gvec_integrand l w ℓ hτ v g))
    (integrableK _ (continuous_Gvec_integrand l w ℓ hτ v' g))]
  congr 1; funext k
  rw [mulVec_add, dotProduct_add, add_smul]

theorem Gvec_smul (g : USign ε) (c : ℂ) (v : V → ℂ) : Gvec l τ w ℓ g (c • v) = c • Gvec l τ w ℓ g v := by
  unfold Gvec
  rw [← integral_smul]
  congr 1; funext k
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mul_smul]

theorem Gfun_mulVec (g : USign ε) (v : V → ℂ) : Gfun l τ w ℓ g *ᵥ v = Gvec l τ w ℓ g v := by
  have hsum : v = ∑ j, v j • Pi.single j (1 : ℂ) := by
    funext x; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ s : Finset V, Gvec l τ w ℓ g (∑ j ∈ s, v j • Pi.single j (1 : ℂ)) =
      ∑ j ∈ s, v j • Gvec l τ w ℓ g (Pi.single j 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := Gvec_smul l w ℓ hτ g 0 0
      simpa using this
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Gvec_add l w ℓ hτ, Gvec_smul l w ℓ hτ, ih]
  conv_rhs => rw [hsum, hlin]
  funext i
  simp only [mulVec, dotProduct, Gfun, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Gfun

/-! ## Covariance of `Gfun` -/

section Cov

variable {n : Type} [Fintype n] {ε : n → ℤˣ} (l : HCParam ε) {V : Type} [Fintype V] [DecidableEq V]
  {τ : maxCompactU ε → Matrix V V ℂ} (w ℓ : V → ℂ) (hτ : IsKRep τ)
include hτ

theorem integrable_fw_integrand (g : USign ε) :
    Integrable (fun k : maxCompactU ε => conj (psi l (g * k)) • (τ k *ᵥ w)) (haarK ε) := by
  have h := (continuous_fw_param l w hτ).comp
    (Continuous.prodMk (continuous_const (y := g)) (continuous_id (X := maxCompactU ε)))
  exact integrableK _ h

/-- **`f_w` is covariant**: `τ(k₀) f_w(g k₀) = f_w(g)`. -/
theorem fw_cov (g : USign ε) (k₀ : maxCompactU ε) : τ k₀ *ᵥ fw l τ w (g * k₀) = fw l τ w g := by
  unfold fw
  rw [← integral_mulVec' _ (integrable_fw_integrand l w hτ _)]
  rw [← integral_mul_left_eq_self (fun k : maxCompactU ε => conj (psi l (g * k)) • (τ k *ᵥ w)) k₀]
  congr 1
  funext k
  rw [mulVec_smul, mulVec_mulVec, ← hτ.map_mul, Subgroup.coe_mul, mul_assoc]

/-- **`G` is covariant on the left**: `G(k₀ g) τ(k₀) = G(g)`. -/
theorem Gvec_left (k₀ : maxCompactU ε) (g : USign ε) (v : V → ℂ) :
    Gvec l τ w ℓ (k₀ * g) (τ k₀ *ᵥ v) = Gvec l τ w ℓ g v := by
  unfold Gvec
  rw [← integral_mul_right_eq_self (fun k : maxCompactU ε => (ℓ ⬝ᵥ (τ k *ᵥ v)) • fw l τ w (k * g)) k₀]
  congr 1
  funext k
  rw [mulVec_mulVec, ← hτ.map_mul, Subgroup.coe_mul, mul_assoc]

/-- **The columns of `G` are covariant**: `τ(k₀) G(g k₀) = G(g)`. -/
theorem Gvec_right (g : USign ε) (k₀ : maxCompactU ε) (v : V → ℂ) :
    τ k₀ *ᵥ Gvec l τ w ℓ (g * k₀) v = Gvec l τ w ℓ g v := by
  unfold Gvec
  rw [← integral_mulVec' _ (integrableK _ (continuous_Gvec_integrand l w ℓ hτ v _))]
  congr 1
  funext k
  rw [mulVec_smul, ← mul_assoc, fw_cov l w hτ]

theorem Gfun_left (k₀ : maxCompactU ε) (g : USign ε) : Gfun l τ w ℓ (k₀ * g) * τ k₀ = Gfun l τ w ℓ g := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, Gfun_mulVec l w ℓ hτ, Gfun_mulVec l w ℓ hτ, Gvec_left l w ℓ hτ]

theorem fw_kmat (k : maxCompactU ε) : fw l τ w (k : USign ε) = τ k⁻¹ *ᵥ Wvec l τ w := by
  unfold fw Wvec
  rw [← integral_mulVec' _ (by simpa using integrable_fw_integrand l w hτ 1)]
  rw [← integral_mul_left_eq_self (fun k' : maxCompactU ε => conj (psi l ((k : USign ε) * k')) • (τ k' *ᵥ w)) k⁻¹]
  congr 1
  funext k'
  rw [mulVec_smul, mulVec_mulVec, ← hτ.map_mul, Subgroup.coe_mul, ← mul_assoc, Subgroup.coe_inv, mul_inv_cancel,
    one_mul]

/-- **`G(1)` is a scalar**: `G(1) v = (ℓ(W) / dim) v`. -/
theorem Gvec_one (v : V → ℂ) : Gvec l τ w ℓ 1 v = ((ℓ ⬝ᵥ Wvec l τ w) / Fintype.card V) • v := by
  unfold Gvec
  simp_rw [mul_one, fw_kmat l w hτ]
  rw [← integral_inv_eq_self]
  simp_rw [inv_inv]
  exact hτ.kavg ℓ (Wvec l τ w) v

end Cov

/-! ## The column of `Gfun` at `w`, and `G(1)` -/

section Coef

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {V : Type} [Fintype V] [DecidableEq V]
  {τ : maxCompactU ε → Matrix V V ℂ} {w ℓ : V → ℂ} (hτ : IsKRep τ) {h : ℝ} (hg : l.HasGap h)
  (hcoef : IsCoef l τ w ℓ)
include hτ hg hcoef

omit hτ hcoef in
theorem psi_kmat (k : maxCompactU ε) : psi l (k : USign ε) = weightMinors l.lowestKType (kmat k) :=
  dsCoeff_of_mem_maxCompactU hg k.2

theorem dot_Wvec : ℓ ⬝ᵥ Wvec l τ w = (l.lowestKType.kTypeNormSq : ℂ) := by
  unfold Wvec
  have hi : Integrable (fun k : maxCompactU ε => conj (psi l (k : USign ε)) • (τ k *ᵥ w)) (haarK ε) := by
    have := integrable_fw_integrand l w hτ 1
    simpa using this
  have hc' : ∀ k, ℓ ⬝ᵥ (τ k *ᵥ w) = weightMinors l.lowestKType (kmat k) := hcoef
  rw [← integral_dotProduct' ℓ hi]
  simp_rw [dotProduct_smul, hc', psi_kmat hg, smul_eq_mul, Complex.conj_mul']
  rw [kTypeNormSq]
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal]

omit hτ hcoef in
theorem conj_integral_weightMinors_psi (b : USign ε) :
    ∫ k, weightMinors l.lowestKType (kmat k) * conj (psi l ((k : USign ε) * b)) ∂haarK ε =
      (l.lowestKType.kTypeNormSq : ℂ) * conj (psi l b) := by
  have e := integral_conj_weightMinors_mul_dsCoeff hg 1 b hg.isKDominant_lowestKType (.inl rfl)
  simp only [↓reduceIte] at e
  have e2 := congrArg conj e
  rw [← integral_conj] at e2
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, one_mul, OneMemClass.coe_one, Units.val_one,
    dsCoeff_one] at e2
  exact e2

/-- **The column of `G` at `w`**: `G(g) w = c_Λ f_w(g)`. -/
theorem Gvec_w (g : USign ε) : Gvec l τ w ℓ g w = (l.lowestKType.kTypeNormSq : ℂ) • fw l τ w g := by
  have hm : Continuous fun k : maxCompactU ε => weightMinors l.lowestKType (kmat k) := by
    have e : (fun k : maxCompactU ε => weightMinors l.lowestKType (kmat k)) =
        fun k : maxCompactU ε => psi l (k : USign ε) :=
      funext fun (k : maxCompactU ε) => (psi_kmat hg k).symm
    rw [e]
    exact (continuous_psi l).comp continuous_subtype_val
  have hc : Continuous fun q : maxCompactU ε × maxCompactU ε =>
      (weightMinors l.lowestKType (kmat q.1) * conj (psi l ((q.1 : USign ε) * g * q.2))) • (τ q.2 *ᵥ w) := by
    have hp := continuous_psi l
    have ht := hτ.continuous
    refine ((hm.comp continuous_fst).mul (Complex.continuous_conj.comp (hp.comp ?_))).smul
      ((ht.comp continuous_snd).matrix_mulVec continuous_const)
    exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd)
  have hc' : ∀ k, ℓ ⬝ᵥ (τ k *ᵥ w) = weightMinors l.lowestKType (kmat k) := hcoef
  unfold Gvec fw
  simp_rw [hc']
  have e1 : ∀ k₁ : maxCompactU ε, weightMinors l.lowestKType (kmat k₁) •
      ∫ k₂, conj (psi l ((k₁ : USign ε) * g * k₂)) • (τ k₂ *ᵥ w) ∂haarK ε =
      ∫ k₂, (weightMinors l.lowestKType (kmat k₁) * conj (psi l ((k₁ : USign ε) * g * k₂))) • (τ k₂ *ᵥ w) ∂haarK ε := by
    intro k₁
    rw [← integral_smul]
    simp_rw [smul_smul]
  simp_rw [e1]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [← integral_smul]
  congr 1
  funext k₂
  rw [integral_smul_const]
  have e2 := conj_integral_weightMinors_psi hg (g * k₂)
  simp_rw [mul_assoc] at e2 ⊢
  rw [e2, smul_smul]

/-- `s = c_Λ / dim`. -/
def sval (l : HCParam ε) (V : Type) [Fintype V] : ℂ := (l.lowestKType.kTypeNormSq : ℂ) / Fintype.card V

theorem Gvec_one' (v : V → ℂ) : Gvec l τ w ℓ 1 v = sval l V • v := by
  rw [Gvec_one l w ℓ hτ, dot_Wvec hτ hg hcoef, sval]

end Coef

/-! ## Decay and square integrability -/

section Decay

variable {n : Type} [Fintype n] [Nonempty n] {ε : n → ℤˣ}

theorem continuous_decay (c : ℕ) : Continuous fun g : USign ε => (2 / ‖g.1.1‖) ^ c := by
  have h : ∀ g : USign ε, ‖g.1.1‖ ≠ 0 := fun g => (zero_lt_one.trans_le (U.one_le_norm g)).ne'
  exact (continuous_const.div (continuous_norm.comp U.continuous_mat) h).pow c

/-- `g ↦ (2/‖g‖)^c` is square integrable for `8 n² < 2 c`. -/
theorem memLp_decay {c : ℕ} (hc : 8 * Fintype.card n ^ 2 < 2 * c) :
    MemLp (fun g : USign ε => (2 / ‖g.1.1‖) ^ c) 2 volume := by
  have hint := (integral_decay_le (volume : Measure (USign ε)) IsProperMap.monoidHom_id hc 1).1
  refine (memLp_two_iff_integrable_sq_norm (continuous_decay c).aestronglyMeasurable).2 ?_
  refine hint.congr (Filter.Eventually.of_forall fun g => ?_)
  have h0 : 0 ≤ 2 / ‖g.1.1‖ := div_nonneg zero_le_two (norm_nonneg _)
  simp only [MonoidHom.id_apply, mul_one]
  rw [Real.norm_of_nonneg (pow_nonneg h0 c), ← pow_mul, mul_comm]

theorem norm_mul_k (g : USign ε) (k : maxCompactU ε) : ‖((g * k : USign ε)).1.1‖ = ‖g.1.1‖ :=
  CStarRing.norm_mul_mem_unitary _ (Psi.kmat_mem_unitary k)

theorem norm_k_mul (k : maxCompactU ε) (g : USign ε) : ‖((k * g : USign ε)).1.1‖ = ‖g.1.1‖ :=
  CStarRing.norm_mem_unitary_mul _ (Psi.kmat_mem_unitary k)

/-- `(2/‖z⁻¹ x‖)^c ≤ ‖x‖^c (2/‖z‖)^c`. -/
theorem decay_shift (z x : USign ε) (c : ℕ) :
    (2 / ‖((z⁻¹ * x : USign ε)).1.1‖) ^ c ≤ ‖x.1.1‖ ^ c * (2 / ‖z.1.1‖) ^ c := by
  have hz : z = x * (z⁻¹ * x)⁻¹ := by group
  have h1 : ‖z.1.1‖ ≤ ‖x.1.1‖ * ‖((z⁻¹ * x : USign ε)).1.1‖ := by
    conv_lhs => rw [hz]
    calc ‖((x * (z⁻¹ * x)⁻¹ : USign ε)).1.1‖ = ‖x.1.1 * ((z⁻¹ * x)⁻¹ : USign ε).1.1‖ := rfl
      _ ≤ ‖x.1.1‖ * ‖((z⁻¹ * x)⁻¹ : USign ε).1.1‖ := norm_mul_le _ _
      _ = ‖x.1.1‖ * ‖((z⁻¹ * x : USign ε)).1.1‖ := by rw [U.norm_inv]
  have hzp : 0 < ‖z.1.1‖ := zero_lt_one.trans_le (U.one_le_norm z)
  have hyp : 0 < ‖((z⁻¹ * x : USign ε)).1.1‖ := zero_lt_one.trans_le (U.one_le_norm _)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ c
  rw [div_le_iff₀ hyp]
  have e : ‖x.1.1‖ * (2 / ‖z.1.1‖) * ‖((z⁻¹ * x : USign ε)).1.1‖ =
      2 * ((‖x.1.1‖ * ‖((z⁻¹ * x : USign ε)).1.1‖) / ‖z.1.1‖) := by ring
  rw [e]
  have : 1 ≤ (‖x.1.1‖ * ‖((z⁻¹ * x : USign ε)).1.1‖) / ‖z.1.1‖ := (one_le_div hzp).2 h1
  linarith

variable (l : HCParam ε) {V : Type} [Fintype V] [DecidableEq V] {τ : maxCompactU ε → Matrix V V ℂ} (w : V → ℂ)
  (hτ : IsKRep τ)

include hτ in
theorem exists_bound_tau : ∃ C, 0 ≤ C ∧ ∀ k : maxCompactU ε, ‖τ k *ᵥ w‖ ≤ C := by
  have hc : Continuous fun k : maxCompactU ε => τ k *ᵥ w := hτ.continuous.matrix_mulVec continuous_const
  obtain ⟨C, hC⟩ := (isCompact_univ (X := maxCompactU ε)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun k => (hC k (Set.mem_univ _)).trans (le_max_left _ _)⟩

include hτ in
/-- **The decay of `f_w`**: `‖f_w(g)‖ ≤ C (2/‖g‖)^c` for `c` at most the gap. -/
theorem norm_fw_le {h : ℝ} (hg : l.HasGap h) {c : ℕ} (hc : (c : ℝ) ≤ h) :
    ∃ C, 0 ≤ C ∧ ∀ g, ‖fw l τ w g‖ ≤ C * (2 / ‖g.1.1‖) ^ c := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_tau w hτ
  refine ⟨C, hC0, fun g => ?_⟩
  unfold fw
  have hb : ∀ k : maxCompactU ε, ‖conj (psi l (g * k)) • (τ k *ᵥ w)‖ ≤ C * (2 / ‖g.1.1‖) ^ c := by
    intro k
    rw [norm_smul, Complex.norm_conj, mul_comm C]
    have h1 : ‖psi l (g * k)‖ ≤ (2 / ‖g.1.1‖) ^ c := by
      have := norm_dsCoeff_le_pow hg hc (g * k)
      rwa [norm_mul_k] at this
    exact mul_le_mul h1 (hC k) (norm_nonneg _) (by positivity)
  have := norm_integral_le_of_norm_le_const (μ := haarK ε) (Filter.Eventually.of_forall hb)
  simpa using this

end Decay

/-! ## The reproducing formula for `Gfun` -/

section Reproduce

variable {n : Type} [Fintype n] [Nonempty n] {ε : n → ℤˣ} {V : Type} [Fintype V] [DecidableEq V]

/-- **The properties of a solution used here**: continuous, square integrable, covariant, and its `ℓ`-coefficient is
fixed by the discrete series projector (`(-l).dsKernel` is `deg_λ ψ_λ`). -/
structure IsGood (l : HCParam ε) (τ : maxCompactU ε → Matrix V V ℂ) (ℓ : V → ℂ) (F : USign ε → V → ℂ) : Prop where
  continuous : Continuous F
  memLp : MemLp F 2 volume
  cov : ∀ (g : USign ε) (k : maxCompactU ε), τ k *ᵥ F (g * k) = F g
  core : ∀ x, ∫ y, (-l).dsKernel y * (ℓ ⬝ᵥ F (x * y)) = ℓ ⬝ᵥ F x

variable {l : HCParam ε} {τ : maxCompactU ε → Matrix V V ℂ} {w ℓ : V → ℂ} {A : ℕ} (hg : l.HasLargeGap A)
  (hτ : IsKRep τ) {F : USign ε → V → ℂ} (hF : IsGood l τ ℓ F)

/-- The decay exponent `4 n² + 1`. -/
abbrev cexp (n : Type) [Fintype n] : ℕ := 4 * Fintype.card n ^ 2 + 1

omit [Nonempty n] in
theorem cexp_two : 8 * Fintype.card n ^ 2 < 2 * cexp n := by unfold cexp; omega

theorem cexp_le : ((cexp n : ℕ) : ℝ) ≤ gapThreshold n A := by
  have h1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  unfold cexp gapThreshold
  push_cast
  nlinarith [sq_nonneg ((Fintype.card n : ℝ) - 1), (A.cast_nonneg : (0 : ℝ) ≤ A)]

include hτ hF in
omit [Nonempty n] in
theorem IsGood.mul_k (g : USign ε) (k : maxCompactU ε) : F (g * k) = τ k⁻¹ *ᵥ F g := by
  rw [← hF.cov g k, mulVec_mulVec, hτ.inv_mul, one_mulVec]

include hF in
omit [Nonempty n] in
theorem IsGood.tau_apply (y : USign ε) (k : maxCompactU ε) : τ k *ᵥ F y = F (y * (k : USign ε)⁻¹) := by
  have := hF.cov (y * (k : USign ε)⁻¹) k
  rwa [inv_mul_cancel_right] at this

theorem norm_dot_le (ℓ v : V → ℂ) : ‖ℓ ⬝ᵥ v‖ ≤ ‖dotCLM ℓ‖ * ‖v‖ := (dotCLM ℓ).le_opNorm v

include hF in
theorem IsGood.integrable_decay {c : ℕ} (hc : 8 * Fintype.card n ^ 2 < 2 * c) :
    Integrable (fun z : USign ε => ‖F z‖ * (2 / ‖z.1.1‖) ^ c) volume :=
  hF.memLp.norm.integrable_mul (memLp_decay hc)

/-- `ψ(g⁻¹) = conj ψ(g)`, in the form `conj ψ(y⁻¹ z) = ψ(z⁻¹ y)`. -/
theorem conj_psi_inv_mul {h : ℝ} (hg : l.HasGap h) (y z : USign ε) :
    conj (psi l (y⁻¹ * z)) = psi l (z⁻¹ * y) := by
  have := dsCoeff_inv hg (y⁻¹ * z)
  simp only [_root_.mul_inv_rev, inv_inv] at this
  exact this.symm

/-- `(-l).dsKernel = deg ψ`. -/
theorem dsKernel_neg_eq {h : ℝ} (hg : l.HasGap h) (y : USign ε) :
    (-l).dsKernel y = ((-l).formalDegree : ℂ) * psi l y := by
  rw [dsKernel, dsCoeff_neg hg, Complex.conj_conj]

include hg in
/-- `ψ` is square integrable. -/
theorem memLp_psi : MemLp (psi l) 2 volume := by
  have hg' : l.HasGap (gapThreshold n A) := hg
  refine (memLp_decay (ε := ε) cexp_two).mono (continuous_psi l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  have h0 : 0 ≤ 2 / ‖g.1.1‖ := div_nonneg zero_le_two (norm_nonneg _)
  rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
  exact norm_dsCoeff_le_pow hg' (cexp_le (A := A)) g

include hg hF in
theorem IsGood.integrable_core (x : USign ε) :
    Integrable (fun y => (-l).dsKernel y * (ℓ ⬝ᵥ F (x * y))) volume := by
  have h1 : MemLp (fun y => (-l).dsKernel y) 2 volume := by
    have := (memLp_psi hg).const_mul (((-l).formalDegree : ℂ))
    refine this.congr_norm ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (continuous_dsKernel (l := -l)).aestronglyMeasurable
    · rw [dsKernel_neg_eq (hg : l.HasGap (gapThreshold n A))]
  have h2 : MemLp (fun y => ℓ ⬝ᵥ F (x * y)) 2 volume := by
    have := ((dotCLM ℓ).comp_memLp' hF.memLp).comp_measurePreserving (measurePreserving_mul_left volume x)
    simpa [dotCLM, Function.comp_def] using this
  exact h1.integrable_mul h2

include hg in
theorem IsGood.add {F G : USign ε → V → ℂ} (hF : IsGood l τ ℓ F) (hG : IsGood l τ ℓ G) :
    IsGood l τ ℓ (F + G) where
  continuous := hF.continuous.add hG.continuous
  memLp := hF.memLp.add hG.memLp
  cov g k := by simp [mulVec_add, hF.cov, hG.cov]
  core x := by
    simp only [Pi.add_apply, dotProduct_add, mul_add]
    rw [integral_add (hF.integrable_core hg x) (hG.integrable_core hg x), hF.core, hG.core]

theorem IsGood.smul {F : USign ε → V → ℂ} (hF : IsGood l τ ℓ F) (a : ℂ) : IsGood l τ ℓ (a • F) where
  continuous := hF.continuous.const_smul a
  memLp := hF.memLp.const_smul a
  cov g k := by simp [mulVec_smul, hF.cov]
  core x := by
    simp only [Pi.smul_apply, dotProduct_smul, smul_eq_mul, mul_left_comm _ a]
    rw [integral_const_mul, hF.core]

include hg in
theorem IsGood.sub {F G : USign ε → V → ℂ} (hF : IsGood l τ ℓ F) (hG : IsGood l τ ℓ G) :
    IsGood l τ ℓ (F - G) := by
  have := hF.add hg (hG.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem isGood_zero : IsGood l τ ℓ (0 : USign ε → V → ℂ) where
  continuous := continuous_const
  memLp := MemLp.zero
  cov g k := by simp
  core x := by simp

include hg in
theorem isGood_sum {ι : Type} (s : Finset ι) {F : ι → USign ε → V → ℂ} (hF : ∀ i ∈ s, IsGood l τ ℓ (F i)) :
    IsGood l τ ℓ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGood_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add hg (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

include hg hτ hF in
/-- **The reproducing formula for `Gfun`**, given the projector identity (`IsGood.core`):
`∫ G(y⁻¹ x) F(y) dy = deg⁻¹ (ℓ(w) / dim) F(x)`. -/
theorem integral_Gvec (x : USign ε) :
    Integrable (fun y => Gvec l τ w ℓ (y⁻¹ * x) (F y)) volume ∧
    ∫ y, Gvec l τ w ℓ (y⁻¹ * x) (F y) =
      (((-l).formalDegree : ℂ)⁻¹ * ((ℓ ⬝ᵥ w) / Fintype.card V)) • F x := by
  have hg' : l.HasGap (gapThreshold n A) := hg
  obtain ⟨C, hC0, hC⟩ := norm_fw_le l w hτ hg' (cexp_le (A := A))
  obtain ⟨Cτ, hCτ0, hCτ⟩ := exists_bound_tau w hτ
  set c := cexp n
  set d := (-l).formalDegree
  have hd : (0 : ℝ) < d := formalDegree_pos hg.neg
  have hFc := hF.continuous
  have hfw := continuous_fw l w hτ
  have hψ := continuous_psi l
  -- the function `Ψ`
  set Ψ : USign ε → V → ℂ := fun z => (ℓ ⬝ᵥ F z) • fw l τ w (z⁻¹ * x) with hΨdef
  have hΨc : Continuous Ψ := ((continuous_const.dotProduct hFc).smul (hfw.comp (continuous_inv.mul continuous_const)))
  have hB := (hF.integrable_decay cexp_two).const_mul (‖dotCLM ℓ‖ * C * ‖x.1.1‖ ^ c)
  have hΨi : Integrable Ψ volume := by
    refine hB.mono' hΨc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    calc ‖ℓ ⬝ᵥ F z‖ * ‖fw l τ w (z⁻¹ * x)‖ ≤ (‖dotCLM ℓ‖ * ‖F z‖) * (C * (‖x.1.1‖ ^ c * (2 / ‖z.1.1‖) ^ c)) :=
          mul_le_mul (norm_dot_le ℓ _) ((hC _).trans (mul_le_mul_of_nonneg_left (decay_shift z x c) hC0))
            (norm_nonneg _) (by positivity)
      _ = ‖dotCLM ℓ‖ * C * ‖x.1.1‖ ^ c * (‖F z‖ * (2 / ‖z.1.1‖) ^ c) := by ring
  -- Step A: the integrand is `Ψ(y k⁻¹)` integrated over `k`
  have hA : ∀ y, Gvec l τ w ℓ (y⁻¹ * x) (F y) = ∫ k, Ψ (y * (k : USign ε)⁻¹) ∂haarK ε := by
    intro y
    unfold Gvec
    congr 1
    funext k
    rw [hF.tau_apply]
    simp only [hΨdef, _root_.mul_inv_rev, inv_inv, mul_assoc]
  have hmp : MeasurePreserving (fun p : maxCompactU ε × USign ε => (p.1, p.2 * (p.1 : USign ε)⁻¹))
      ((haarK ε).prod volume) ((haarK ε).prod volume) :=
    (MeasurePreserving.id (haarK ε)).skew_product (g := fun k y => y * (k : USign ε)⁻¹)
      (by fun_prop) (Filter.Eventually.of_forall fun k => map_mul_right_eq_self volume _)
  have hint2 : Integrable (Function.uncurry fun (k : maxCompactU ε) (y : USign ε) => Ψ (y * (k : USign ε)⁻¹))
      ((haarK ε).prod volume) := by
    have h1 : Integrable (fun p : maxCompactU ε × USign ε => Ψ p.2) ((haarK ε).prod volume) :=
      hΨi.comp_snd (haarK ε)
    have h2 := (hmp.integrable_comp h1.aestronglyMeasurable).2 h1
    exact h2
  have hstepA : ∫ y, Gvec l τ w ℓ (y⁻¹ * x) (F y) = ∫ z, Ψ z := by
    simp_rw [hA]
    rw [← integral_integral_swap hint2]
    simp_rw [integral_mul_right_eq_self Ψ]
    simp
  have hintA : Integrable (fun y => Gvec l τ w ℓ (y⁻¹ * x) (F y)) volume := by
    simp_rw [hA]
    exact (hint2.swap).integral_prod_left
  refine ⟨hintA, ?_⟩
  rw [hstepA]
  -- Step B: swap with the integral defining `f_w`
  have hfwdef : ∀ z, Ψ z = ∫ k, ((ℓ ⬝ᵥ F z) * conj (psi l (z⁻¹ * x * k))) • (τ k *ᵥ w) ∂haarK ε := by
    intro z
    simp only [hΨdef, fw]
    rw [← integral_smul]
    simp_rw [smul_smul]
  have hint3 : Integrable (Function.uncurry fun (z : USign ε) (k : maxCompactU ε) =>
      ((ℓ ⬝ᵥ F z) * conj (psi l (z⁻¹ * x * k))) • (τ k *ᵥ w)) (volume.prod (haarK ε)) := by
    have hB2 := (hF.integrable_decay cexp_two).const_mul (Cτ * ‖dotCLM ℓ‖ * ‖x.1.1‖ ^ c)
    have hB' := hB2.comp_fst (haarK ε)
    refine hB'.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine ((continuous_const.dotProduct (hFc.comp continuous_fst)).mul
        (Complex.continuous_conj.comp (hψ.comp ?_))).smul
        ((hτ.continuous.comp continuous_snd).matrix_mulVec continuous_const)
      exact ((continuous_inv.comp continuous_fst).mul continuous_const).mul
        (continuous_subtype_val.comp continuous_snd)
    · simp only [Function.uncurry]
      rw [norm_smul, norm_mul, Complex.norm_conj]
      have h1 : ‖psi l (p.1⁻¹ * x * p.2)‖ ≤ ‖x.1.1‖ ^ c * (2 / ‖p.1.1.1‖) ^ c := by
        have := norm_dsCoeff_le_pow hg' (cexp_le (A := A)) (p.1⁻¹ * x * p.2)
        rw [norm_mul_k] at this
        exact this.trans (decay_shift p.1 x c)
      calc ‖ℓ ⬝ᵥ F p.1‖ * ‖psi l (p.1⁻¹ * x * p.2)‖ * ‖τ p.2 *ᵥ w‖
          ≤ (‖dotCLM ℓ‖ * ‖F p.1‖) * (‖x.1.1‖ ^ c * (2 / ‖p.1.1.1‖) ^ c) * Cτ :=
            mul_le_mul (mul_le_mul (norm_dot_le ℓ _) h1 (norm_nonneg _) (by positivity)) (hCτ _)
              (norm_nonneg _) (by positivity)
        _ = Cτ * ‖dotCLM ℓ‖ * ‖x.1.1‖ ^ c * (‖F p.1‖ * (2 / ‖p.1.1.1‖) ^ c) := by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hfwdef), integral_integral_swap hint3]
  simp_rw [integral_smul_const]
  have hinner : ∀ k : maxCompactU ε,
      ∫ z, (ℓ ⬝ᵥ F z) * conj (psi l (z⁻¹ * x * k)) = (d : ℂ)⁻¹ * (ℓ ⬝ᵥ F (x * k)) := by
    intro k
    have e1 : ∀ z : USign ε, conj (psi l (z⁻¹ * x * k)) = psi l ((x * k)⁻¹ * z) := fun z => by
      rw [mul_assoc]; exact conj_psi_inv_mul hg' z (x * k)
    simp_rw [e1]
    rw [← integral_mul_left_eq_self _ (x * (k : USign ε))]
    simp_rw [inv_mul_cancel_left]
    have hc := hF.core (x * k)
    simp_rw [dsKernel_neg_eq hg'] at hc
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [← hc, ← integral_const_mul]
    congr 1
    funext z
    field_simp
    rfl
  simp_rw [hinner, hF.mul_k hτ, mul_smul]
  rw [integral_smul, hτ.kavg, smul_smul]

end Reproduce

/-! ## Uniqueness: a kernel which vanishes at `1` vanishes -/

section Unique

variable {n : Type} [Fintype n] [Nonempty n] {ε : n → ℤˣ} {V : Type} [Fintype V] [DecidableEq V]
  {l : HCParam ε} {τ : maxCompactU ε → Matrix V V ℂ} {w ℓ : V → ℂ} {A : ℕ} (hg : l.HasLargeGap A)
  (hτ : IsKRep τ) (hcoef : IsCoef l τ w ℓ)

include hτ hcoef in
omit [Nonempty n] in
theorem dot_w : ℓ ⬝ᵥ w = 1 := by
  have := hcoef 1
  rwa [hτ.map_one, one_mulVec, show kmat (1 : maxCompactU ε) = 1 from rfl, weightMinors_one] at this

omit [Nonempty n] in
theorem continuous_mK {h : ℝ} (hg : l.HasGap h) :
    Continuous fun k : maxCompactU ε => weightMinors l.lowestKType (kmat k) := by
  have e : (fun k : maxCompactU ε => weightMinors l.lowestKType (kmat k)) =
      fun k : maxCompactU ε => psi l (k : USign ε) := funext fun (k : maxCompactU ε) => (psi_kmat hg k).symm
  rw [e]
  exact (continuous_psi l).comp continuous_subtype_val

include hτ hcoef in
omit [Nonempty n] in
/-- **`w` is the highest weight vector**: `∫_K conj(m_Λ(k)) τ(k) w dk = c_Λ w`. -/
theorem proj_w {h : ℝ} (hg : l.HasGap h) :
    ∫ k, conj (weightMinors l.lowestKType (kmat k)) • (τ k *ᵥ w) ∂haarK ε =
      (l.lowestKType.kTypeNormSq : ℂ) • w := by
  have hm := continuous_mK hg
  have hi : Integrable (fun k : maxCompactU ε => conj (weightMinors l.lowestKType (kmat k)) • (τ k *ᵥ w))
      (haarK ε) := integrableK _ ((Complex.continuous_conj.comp hm).smul
        (hτ.continuous.matrix_mulVec continuous_const))
  rw [← sub_eq_zero]
  refine hτ.eq_zero_of_dot (ℓ := ℓ) (w := w) (by rw [dot_w hτ hcoef]; exact one_ne_zero) fun k₀ => ?_
  have hi2 : Integrable (fun k : maxCompactU ε =>
      τ k₀ *ᵥ (conj (weightMinors l.lowestKType (kmat k)) • (τ k *ᵥ w))) (haarK ε) :=
    integrableK _ (continuous_const.matrix_mulVec ((Complex.continuous_conj.comp hm).smul
      (hτ.continuous.matrix_mulVec continuous_const)))
  have e : ∀ k : maxCompactU ε, ℓ ⬝ᵥ (τ k₀ *ᵥ (conj (weightMinors l.lowestKType (kmat k)) • (τ k *ᵥ w))) =
      conj (weightMinors l.lowestKType (kmat k)) * l.dsCoeff ((k₀ : USign ε) * k * 1 : USign ε) := by
    intro k
    rw [mulVec_smul, mulVec_mulVec, ← hτ.map_mul, dotProduct_smul, hcoef, smul_eq_mul, mul_one]
    congr 1
    exact (psi_kmat hg (k₀ * k)).symm
  have key : ℓ ⬝ᵥ (τ k₀ *ᵥ ∫ k, conj (weightMinors l.lowestKType (kmat k)) • (τ k *ᵥ w) ∂haarK ε) =
      (l.lowestKType.kTypeNormSq : ℂ) * (ℓ ⬝ᵥ (τ k₀ *ᵥ w)) := by
    rw [← integral_mulVec' _ hi, ← integral_dotProduct' ℓ hi2]
    simp_rw [e]
    have h1 := integral_conj_weightMinors_mul_dsCoeff hg (k₀ : USign ε) 1 hg.isKDominant_lowestKType (.inl rfl)
    simp only [↓reduceIte] at h1
    rw [h1, hcoef k₀, ← psi_kmat hg k₀]
    simp
  rw [mulVec_sub, dotProduct_sub, key, mulVec_smul, dotProduct_smul, smul_eq_mul, sub_self]

/-- `(2/‖Y g‖)^c ≤ ‖Y‖^c (2/‖g‖)^c`. -/
theorem decay_mul_left (Y g : USign ε) (c : ℕ) :
    (2 / ‖((Y * g : USign ε)).1.1‖) ^ c ≤ ‖Y.1.1‖ ^ c * (2 / ‖g.1.1‖) ^ c := by
  have h1 : ‖g.1.1‖ ≤ ‖Y.1.1‖ * ‖((Y * g : USign ε)).1.1‖ := by
    have hg : g = Y⁻¹ * (Y * g) := by group
    conv_lhs => rw [hg]
    calc ‖((Y⁻¹ * (Y * g) : USign ε)).1.1‖ = ‖(Y⁻¹ : USign ε).1.1 * ((Y * g : USign ε)).1.1‖ := rfl
      _ ≤ ‖(Y⁻¹ : USign ε).1.1‖ * ‖((Y * g : USign ε)).1.1‖ := norm_mul_le _ _
      _ = ‖Y.1.1‖ * ‖((Y * g : USign ε)).1.1‖ := by rw [U.norm_inv]
  have hgp : 0 < ‖g.1.1‖ := zero_lt_one.trans_le (U.one_le_norm g)
  have hyp : 0 < ‖((Y * g : USign ε)).1.1‖ := zero_lt_one.trans_le (U.one_le_norm _)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ c
  rw [div_le_iff₀ hyp]
  have e : ‖Y.1.1‖ * (2 / ‖g.1.1‖) * ‖((Y * g : USign ε)).1.1‖ =
      2 * ((‖Y.1.1‖ * ‖((Y * g : USign ε)).1.1‖) / ‖g.1.1‖) := by ring
  rw [e]
  have : 1 ≤ (‖Y.1.1‖ * ‖((Y * g : USign ε)).1.1‖) / ‖g.1.1‖ := (one_le_div hgp).2 h1
  linarith

include hg in
/-- **The `K`-projection moves to `ψ`** (square-integrable version of `integral_mul_dsCoeff_translate` of the
compact edition): if `Θ` is square integrable and `∫_K conj(m_Λ(k)) Θ(k⁻¹ g) dk = c_Λ Θ(g)`, then
`∫ Θ(g) ψ(X g) dg = ψ(X) ∫ Θ(g) ψ(g) dg`. -/
theorem integral_mul_psi {Θ : USign ε → ℂ} (hΘc : Continuous Θ) (hΘ : MemLp Θ 2 volume)
    (hw : ∀ g, ∫ k, conj (weightMinors l.lowestKType (kmat k)) * Θ ((k : USign ε)⁻¹ * g) ∂haarK ε =
      (l.lowestKType.kTypeNormSq : ℂ) * Θ g) (X : USign ε) :
    ∫ g, Θ g * psi l (X * g) = psi l X * ∫ g, Θ g * psi l g := by
  have hg' : l.HasGap (gapThreshold n A) := hg
  set c := cexp n
  set m : maxCompactU ε → ℂ := fun k => conj (weightMinors l.lowestKType (kmat k)) with hmdef
  have hm : Continuous m := Complex.continuous_conj.comp (continuous_mK hg')
  obtain ⟨M, hM⟩ := (isCompact_univ (X := maxCompactU ε)).exists_bound_of_continuousOn hm.continuousOn
  have hψ := continuous_psi l
  have hdec : Integrable (fun g : USign ε => ‖Θ g‖ * (2 / ‖g.1.1‖) ^ c) volume :=
    hΘ.norm.integrable_mul (memLp_decay cexp_two)
  -- `Φ₂(k, g) = m(k) Θ(g) ψ(X k g)`
  set Φ₂ : maxCompactU ε × USign ε → ℂ := fun p => m p.1 * Θ p.2 * psi l (X * p.1 * p.2) with hΦ₂
  have hΦ₂c : Continuous Φ₂ := by
    refine ((hm.comp continuous_fst).mul (hΘc.comp continuous_snd)).mul (hψ.comp ?_)
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_snd
  have hΦ₂i : Integrable Φ₂ ((haarK ε).prod volume) := by
    have hB := (hdec.const_mul (max M 0 * ‖X.1.1‖ ^ c)).comp_snd (haarK ε)
    refine hB.mono' hΦ₂c.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp only [hΦ₂, norm_mul]
    have h1 : ‖psi l (X * p.1 * p.2)‖ ≤ ‖X.1.1‖ ^ c * (2 / ‖p.2.1.1‖) ^ c := by
      have := norm_dsCoeff_le_pow hg' (cexp_le (A := A)) (X * (p.1 : USign ε) * p.2)
      refine this.trans ((decay_mul_left (X * (p.1 : USign ε)) p.2 c).trans_eq ?_)
      rw [norm_mul_k]
    have h2 : ‖m p.1‖ ≤ max M 0 := (hM p.1 (Set.mem_univ _)).trans (le_max_left _ _)
    calc ‖m p.1‖ * ‖Θ p.2‖ * ‖psi l (X * p.1 * p.2)‖
        ≤ max M 0 * ‖Θ p.2‖ * (‖X.1.1‖ ^ c * (2 / ‖p.2.1.1‖) ^ c) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h1 (norm_nonneg _) (by positivity)
      _ = max M 0 * ‖X.1.1‖ ^ c * (‖Θ p.2‖ * (2 / ‖p.2.1.1‖) ^ c) := by ring
  have hmp : MeasurePreserving (fun p : maxCompactU ε × USign ε => (p.1, (p.1 : USign ε)⁻¹ * p.2))
      ((haarK ε).prod volume) ((haarK ε).prod volume) :=
    (MeasurePreserving.id (haarK ε)).skew_product (g := fun k y => (k : USign ε)⁻¹ * y) (by fun_prop)
      (Filter.Eventually.of_forall fun k => map_mul_left_eq_self volume _)
  set Φ₁ : maxCompactU ε × USign ε → ℂ := fun p => m p.1 * Θ ((p.1 : USign ε)⁻¹ * p.2) * psi l (X * p.2)
    with hΦ₁def
  have hΦ₁ : Φ₁ = Φ₂ ∘ (fun p : maxCompactU ε × USign ε => (p.1, (p.1 : USign ε)⁻¹ * p.2)) := by
    funext p
    simp only [hΦ₁def, hΦ₂, Function.comp, mul_assoc, mul_inv_cancel_left]
  have hΦ₁i : Integrable Φ₁ ((haarK ε).prod volume) := by
    rw [hΦ₁]; exact (hmp.integrable_comp hΦ₂i.aestronglyMeasurable).2 hΦ₂i
  have hc0 : (l.lowestKType.kTypeNormSq : ℂ) ≠ 0 := by exact_mod_cast (kTypeNormSq_pos _).ne'
  apply mul_left_cancel₀ hc0
  calc (l.lowestKType.kTypeNormSq : ℂ) * ∫ g, Θ g * psi l (X * g)
      = ∫ g : USign ε, ∫ k, Φ₁ (k, g) ∂haarK ε := by
        rw [← integral_const_mul]
        congr 1; funext g
        simp only [hΦ₁def]
        rw [integral_mul_const, hw g]
        ring
    _ = ∫ k, (∫ g : USign ε, Φ₁ (k, g)) ∂haarK ε := by
        rw [integral_integral_swap]
        exact hΦ₁i.swap
    _ = ∫ k, (∫ g : USign ε, Φ₂ (k, g)) ∂haarK ε := by
        congr 1; funext k
        rw [← integral_mul_left_eq_self (fun g => Φ₁ (k, g)) (k : USign ε)]
        congr 1; funext g
        simp only [hΦ₁def, hΦ₂, inv_mul_cancel_left, mul_assoc]
    _ = ∫ g : USign ε, ∫ k, Φ₂ (k, g) ∂haarK ε := integral_integral_swap hΦ₂i
    _ = ∫ g, Θ g * ((l.lowestKType.kTypeNormSq : ℂ) * (psi l X * psi l g)) := by
        congr 1; funext g
        have h3 := integral_conj_weightMinors_mul_dsCoeff hg' X g hg'.isKDominant_lowestKType (.inl rfl)
        simp only [↓reduceIte] at h3
        rw [← h3, ← integral_const_mul]
        congr 1; funext k
        simp only [hΦ₂, hmdef]
        ring
    _ = (l.lowestKType.kTypeNormSq : ℂ) * (psi l X * ∫ g, Θ g * psi l g) := by
        rw [← integral_const_mul, ← integral_const_mul]
        congr 1; funext g
        ring

include hg hτ hcoef in
/-- **A kernel vanishing at `1` vanishes** (multiplicity one). Let `D` be continuous with values in matrices such
that every left translate of every column is `IsGood`, covariant on the left (`D(k g) τ(k) = D(g)`), with `D(1) = 0`.
Then `D = 0`. The function `Θ(z) = ℓ(D(z) w)` is fixed by the projector (`IsGood.core`) and highest on the left
(`proj_w`), so `Θ(h) = deg ψ(h⁻¹) ∫ Θ ψ` (`integral_mul_psi`); `Θ(1) = 0` gives `Θ = 0`, and Schur's lemma
(`IsKRep.kavg`) gives `D = 0`. -/
theorem eq_zero_of_good {D : USign ε → Matrix V V ℂ}
    (hgood : ∀ (h : USign ε) (e : V → ℂ), IsGood l τ ℓ (fun y => D (h * y) *ᵥ e))
    (hleft : ∀ (k : maxCompactU ε) (g : USign ε), D (k * g) * τ k = D g) (h1 : D 1 = 0) : D = 0 := by
  have hg' : l.HasGap (gapThreshold n A) := hg
  have hgood1 : ∀ e : V → ℂ, IsGood l τ ℓ (fun y => D y *ᵥ e) := fun e => by
    simpa using hgood 1 e
  have hlw : ℓ ⬝ᵥ w = 1 := dot_w hτ hcoef
  -- `D(k⁻¹ g) = D(g) τ(k)`
  have hDinv : ∀ (k : maxCompactU ε) (g : USign ε), D ((k : USign ε)⁻¹ * g) = D g * τ k := by
    intro k g
    have := hleft k⁻¹ g
    rw [← this, Matrix.mul_assoc, hτ.inv_mul, Matrix.mul_one, Subgroup.coe_inv]
  set Θ : USign ε → ℂ := fun z => ℓ ⬝ᵥ (D z *ᵥ w) with hΘdef
  have hΘc : Continuous Θ := continuous_const.dotProduct (hgood1 w).continuous
  have hΘ2 : MemLp Θ 2 volume := by
    have := (dotCLM ℓ).comp_memLp' (hgood1 w).memLp
    simpa [dotCLM, Function.comp_def] using this
  -- `Θ` is highest on the left
  have hw : ∀ g, ∫ k, conj (weightMinors l.lowestKType (kmat k)) * Θ ((k : USign ε)⁻¹ * g) ∂haarK ε =
      (l.lowestKType.kTypeNormSq : ℂ) * Θ g := by
    intro g
    have hi : Integrable (fun k : maxCompactU ε => conj (weightMinors l.lowestKType (kmat k)) • (τ k *ᵥ w))
        (haarK ε) := integrableK _ ((Complex.continuous_conj.comp (continuous_mK hg')).smul
          (hτ.continuous.matrix_mulVec continuous_const))
    have e : ∀ k : maxCompactU ε, conj (weightMinors l.lowestKType (kmat k)) * Θ ((k : USign ε)⁻¹ * g) =
        ℓ ⬝ᵥ (D g *ᵥ (conj (weightMinors l.lowestKType (kmat k)) • (τ k *ᵥ w))) := by
      intro k
      rw [hΘdef]
      simp only
      rw [hDinv, ← mulVec_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul]
    simp_rw [e]
    rw [integral_dotProduct' ℓ ((integrableK _ ?_)), integral_mulVec' _ hi, proj_w hτ hcoef hg', mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    exact continuous_const.matrix_mulVec ((Complex.continuous_conj.comp (continuous_mK hg')).smul
      (hτ.continuous.matrix_mulVec continuous_const))
  -- `Θ(h) = deg ψ(h⁻¹) C`
  set d := (-l).formalDegree
  set C := ∫ g, Θ g * psi l g
  have hΘh : ∀ h, Θ h = (d : ℂ) * (psi l h⁻¹ * C) := by
    intro h
    have hc := (hgood h w).core 1
    simp only [one_mul, mul_one] at hc
    simp_rw [dsKernel_neg_eq hg'] at hc
    rw [hΘdef]
    simp only
    rw [← hc, ← integral_mul_psi hg hΘc hΘ2 hw h⁻¹]
    rw [← integral_mul_left_eq_self (fun z => Θ z * psi l (h⁻¹ * z)) h, ← integral_const_mul]
    congr 1
    funext y
    simp only [hΘdef, inv_mul_cancel_left]
    ring
  have hC : C = 0 := by
    have h0 := hΘh 1
    have hΘ1 : Θ 1 = 0 := by simp [hΘdef, h1]
    rw [hΘ1, inv_one] at h0
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (formalDegree_pos hg.neg).ne'
    have hψ1 : psi l 1 = 1 := by simp [psi]
    rw [hψ1, one_mul] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left hd
  have hΘ0 : ∀ z, Θ z = 0 := fun z => by rw [hΘh, hC]; ring
  -- `D(z) τ(k) w = 0`
  have hu : ∀ z (k : maxCompactU ε), D z *ᵥ (τ k *ᵥ w) = 0 := by
    intro z k
    refine hτ.eq_zero_of_dot (ℓ := ℓ) (w := w) (by rw [hlw]; exact one_ne_zero) fun k' => ?_
    rw [(hgood1 (τ k *ᵥ w)).tau_apply, mulVec_mulVec, ← hDinv]
    exact hΘ0 _
  funext z
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have e := congrArg (fun v => D z *ᵥ v) (hτ.kavg ℓ w (Pi.single j 1))
  rw [← integral_mulVec' _ (integrableK _ (by have := hτ.continuous; fun_prop))] at e
  simp_rw [mulVec_smul, hu, smul_zero, integral_zero, hlw] at e
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    exact Subsingleton.elim _ _
  · have hc : (1 : ℂ) / (Fintype.card V : ℂ) ≠ 0 := div_ne_zero one_ne_zero (by exact_mod_cast hV)
    rw [Pi.zero_apply, zero_mulVec]
    exact (smul_eq_zero.1 e.symm).resolve_left hc

include hg in
theorem isGood_of_columns {D : USign ε → Matrix V V ℂ} (hD : ∀ j, IsGood l τ ℓ (fun y => D y *ᵥ Pi.single j 1))
    (e : V → ℂ) : IsGood l τ ℓ (fun y => D y *ᵥ e) := by
  have h := isGood_sum hg Finset.univ (F := fun j => e j • fun y => D y *ᵥ Pi.single j 1)
    (fun j _ => (hD j).smul (e j))
  convert h using 1
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply]
  conv_lhs => rw [show e = ∑ j, e j • Pi.single j (1 : ℂ) by funext x; simp [Finset.sum_apply, Pi.single_apply]]
  rw [mulVec_sum]
  simp [mulVec_smul]

include hg hτ hcoef in
/-- `eq_zero_of_good` with the hypothesis on the columns `e_j` only. -/
theorem eq_zero_of_good' {D : USign ε → Matrix V V ℂ}
    (hgood : ∀ (h : USign ε) (j : V), IsGood l τ ℓ (fun y => D (h * y) *ᵥ Pi.single j 1))
    (hleft : ∀ (k : maxCompactU ε) (g : USign ε), D (k * g) * τ k = D g) (h1 : D 1 = 0) : D = 0 :=
  eq_zero_of_good hg hτ hcoef (fun h e => isGood_of_columns hg (D := fun y => D (h * y)) (hgood h) e) hleft h1

end Unique

/-! ## The columns of `Gfun` are combinations of left translates of `f_w` -/

section Columns

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Type} [Fintype V] [DecidableEq V]
  {l : HCParam ε} {τ : maxCompactU ε → Matrix V V ℂ} {w ℓ : V → ℂ} (hτ : IsKRep τ) (hcoef : IsCoef l τ w ℓ)

include hτ hcoef in
/-- **The vectors `τ(k) w` span**: every `e` is a finite combination of them. -/
theorem exists_span (e : V → ℂ) :
    ∃ c : maxCompactU ε →₀ ℂ, (c.sum fun k a => a • (τ k *ᵥ w)) = e := by
  have hlw : ℓ ⬝ᵥ w = 1 := dot_w hτ hcoef
  have htop : Submodule.span ℂ (Set.range fun k : maxCompactU ε => τ k *ᵥ w) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    apply hf0
    have hβ : (fun j => f (Pi.single j 1)) = 0 := by
      refine hτ.eq_zero_of_dot' (ℓ := ℓ) (by rw [hlw]; exact one_ne_zero) fun k => ?_
      have hk : f (τ k *ᵥ w) = 0 := by
        have : f (τ k *ᵥ w) ∈ (Submodule.span ℂ (Set.range fun k : maxCompactU ε => τ k *ᵥ w)).map f :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
        rw [hf] at this
        simpa using this
      rw [← hk]
      conv_rhs => rw [show τ k *ᵥ w = ∑ j, (τ k *ᵥ w) j • Pi.single j (1 : ℂ) by
        funext x; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      simp [dotProduct, mul_comm]
    refine LinearMap.ext fun x => ?_
    have hx : x = ∑ j, x j • Pi.single j (1 : ℂ) := by funext y; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp only [map_smul, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun hβ j
    simp only [Pi.zero_apply] at this
    rw [this, smul_zero]
  have he : e ∈ Submodule.span ℂ (Set.range fun k : maxCompactU ε => τ k *ᵥ w) := by rw [htop]; trivial
  exact (Finsupp.mem_span_range_iff_exists_finsupp).1 he

include hτ in
theorem Gvec_tau (k : maxCompactU ε) (g : USign ε) (v : V → ℂ) :
    Gvec l τ w ℓ g (τ k *ᵥ v) = Gvec l τ w ℓ ((k : USign ε)⁻¹ * g) v := by
  have := Gvec_left l w ℓ hτ k ((k : USign ε)⁻¹ * g) v
  rwa [mul_inv_cancel_left] at this

include hτ hcoef in
/-- **The column of `G` at `e`**: `G(g) e = c_Λ Σ a_k f_w(k⁻¹ g)`. -/
theorem Gvec_column {h : ℝ} (hg : l.HasGap h) (e : V → ℂ) :
    ∃ c : maxCompactU ε →₀ ℂ, ∀ g, Gvec l τ w ℓ g e =
      c.sum fun k a => (a * l.lowestKType.kTypeNormSq) • fw l τ w ((k : USign ε)⁻¹ * g) := by
  obtain ⟨c, hc⟩ := exists_span hτ hcoef e
  refine ⟨c, fun g => ?_⟩
  rw [← hc]
  unfold Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := Gvec_smul l w ℓ hτ g 0 0
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Gvec_add l w ℓ hτ, ih, Gvec_smul l w ℓ hτ,
      Gvec_tau hτ, Gvec_w hτ hg hcoef, smul_smul]

end Columns

/-! ## Schur's lemma for irreducible families and their tensor products -/

section Schur

/-- **Schur's lemma**: a matrix commuting with an irreducible family of matrices is a scalar. -/
theorem scalar_of_irred {X d : Type} [Fintype d] [DecidableEq d] (S : X → Matrix d d ℂ)
    (hirr : ∀ V : Submodule ℂ (d → ℂ), (∀ x, ∀ v ∈ V, S x *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (M : Matrix d d ℂ) (hM : ∀ x, M * S x = S x * M) : ∃ c : ℂ, M = c • (1 : Matrix d d ℂ) := by
  by_cases hd : IsEmpty d
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty d := not_isEmpty_iff.1 hd
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let V := LinearMap.ker (Matrix.toLin' (M - c • (1 : Matrix d d ℂ)))
  have hVinv : ∀ x, ∀ u ∈ V, S x *ᵥ u ∈ V := by
    intro x u hu
    simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply] at hu ⊢
    have e : (M - c • (1 : Matrix d d ℂ)) * S x = S x * (M - c • 1) := by
      rw [Matrix.sub_mul, hM x, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [mulVec_mulVec, e, ← mulVec_mulVec, hu, mulVec_zero]
  have hvV : v ∈ V := by
    simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply]
    have := hv.apply_eq_smul
    rw [Matrix.toLin'_apply] at this
    rw [sub_mulVec, this, smul_mulVec, one_mulVec, sub_self]
  rcases hirr V hVinv with h | h
  · exact absurd ((Submodule.eq_bot_iff V).1 h v hvV) hv.2
  · refine ⟨c, ?_⟩
    rw [← sub_eq_zero]
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have : Pi.single j 1 ∈ V := h ▸ Submodule.mem_top
    simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply] at this
    rw [this, zero_mulVec]


end Schur

end TheoryLayer.Proofs.DiscreteSeries.KernelMath
