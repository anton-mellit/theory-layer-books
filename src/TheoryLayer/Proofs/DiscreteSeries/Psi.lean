import Mathlib
import TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.FlenstedJensen.KTypeProjection
import TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.FlenstedJensen.PsiDecay
import TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.FlenstedJensen.PsiSmooth
import TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.Haar.RegularRepL2

/-!
# The Flensted-Jensen function `ψ` on matrices near `U(p,q)` (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. It uses only Mathlib and the compact
edition of the proof of the Riemann hypothesis (root namespace there: `HCParam.dsCoeff`, `maxCompactU`, `haarK`).

* `goodSet l`: the matrices `M` such that `ψ` is analytic at `M k` for every `k` in `K`. It is open
  (`isOpen_goodSet`) and contains `U(J)` (`mem_goodSet`).
* `hasFDerivAt_integral_family`: differentiation under the integral sign over `K`, for an analytic family.
* `Kills l c`: the coefficient `c` on `K` is orthogonal to all `k ↦ ψ(x k b)`. It is a submodule (`killsSubmodule`),
  invariant under two-sided translations (`Kills.translate`); it holds for `m_ν` when `ν` is excluded by the
  K-type lemma (`kills_weightMinors`); and it passes to right derivatives (`Kills.deriv`).
-/

noncomputable section

open MeasureTheory ComplexConjugate Matrix Filter Topology Matrix.Norms.L2Operator

namespace TheoryLayer.Proofs.DiscreteSeries.Psi

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-- The matrix of an element of `K`. -/
abbrev kmat (k : maxCompactU ε) : Matrix n n ℂ := k.1.1.1

@[fun_prop] theorem continuous_kmat : Continuous (kmat (ε := ε)) := by
  unfold kmat; fun_prop

/-! ## Differentiation under the integral sign, for an analytic family -/

section Family

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] [R1Space K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

/-- **Differentiation under the integral sign over a compact space**, for `x ↦ Θ(x, ι k)` analytic at `p` for every
`k`: the integral is differentiable at `p`, with the integral of the derivatives as derivative. -/
theorem hasFDerivAt_integral_family {ι : K → F} (hι : Continuous ι) (Θ : E × F → ℂ) {p : E}
    (h : ∀ k, AnalyticAt ℂ Θ (p, ι k)) :
    ∃ D : E →L[ℂ] ℂ, HasFDerivAt (fun x => ∫ k, Θ (x, ι k) ∂μ) D p ∧
      ∀ Y, D Y = ∫ k, fderiv ℂ (fun x => Θ (x, ι k)) p Y ∂μ := by
  obtain ⟨g, hg, hev⟩ := IsAnalyticFamily.of_analyticAt hι Θ h
  have hd := hg.differentiableAt.hasFDerivAt
  have hint : (fun x => ∫ k, Θ (x, ι k) ∂μ) =ᶠ[𝓝 p] fun x => strongIntegral μ (ContinuousMap.evalCLM ℂ) (g x) :=
    hev.mono fun x hx => by
      show _ = strongIntegral μ (ContinuousMap.evalCLM ℂ) (g x)
      rw [strongIntegral_eval, hx]
  refine ⟨(strongIntegral μ (ContinuousMap.evalCLM ℂ)).comp (fderiv ℂ g p),
    (((strongIntegral μ (ContinuousMap.evalCLM ℂ)).hasFDerivAt).comp p hd).congr_of_eventuallyEq hint, fun Y => ?_⟩
  rw [ContinuousLinearMap.comp_apply, strongIntegral_eval]
  congr 1
  funext k
  have h1 := ((ContinuousMap.evalCLM ℂ k : C(K, ℂ) →L[ℂ] ℂ).hasFDerivAt (x := g p)).comp p hd
  have h2 : (⇑(ContinuousMap.evalCLM ℂ k : C(K, ℂ) →L[ℂ] ℂ) ∘ g) =ᶠ[𝓝 p] fun x => Θ (x, ι k) :=
    hev.mono fun x hx => by simp [hx]
  have h3 := (h1.congr_of_eventuallyEq h2.symm)
  rw [h3.fderiv]
  rfl

end Family


/-! ## The set where `ψ` is analytic on `M K` -/

section Good

variable (l : HCParam ε)

/-- The matrices `M` with `ψ` analytic at `M k` for every `k` in `K`. -/
def goodSet : Set (Matrix n n ℂ) := {M | ∀ k : maxCompactU ε, AnalyticAt ℂ l.dsCoeff (M * kmat k)}

theorem isOpen_goodSet : IsOpen (goodSet l) := by
  rw [isOpen_iff_mem_nhds]
  intro M hM
  have := (isCompact_univ (X := maxCompactU ε)).eventually_forall_mem (x₀ := M) (fun x k => x * kmat k)
    {z | AnalyticAt ℂ l.dsCoeff z} (fun k _ => (isOpen_analyticAt ℂ _).mem_nhds (hM k))
  exact this.mono fun x hx k => hx k (Set.mem_univ _)

theorem coe_mul_kmat (g : USign ε) (k : maxCompactU ε) : ((g * k.1 : USign ε) : Matrix n n ℂ) = g.1.1 * kmat k :=
  rfl

theorem mem_goodSet (g : USign ε) : g.1.1 ∈ goodSet l := fun k => by
  have := l.analyticAt_dsCoeff (g * k.1)
  exact this

/-- The integral `∫_K ψ(M k) c(k) dk`. -/
def psiInt (c : maxCompactU ε → ℂ) (M : Matrix n n ℂ) : ℂ := ∫ k, l.dsCoeff (M * kmat k) * c k ∂haarK ε

/-- **Derivative of `M ↦ ∫_K ψ(M k) c(k) dk`** on the good set. -/
theorem hasFDerivAt_psiInt {c : maxCompactU ε → ℂ} (hc : Continuous c) {M : Matrix n n ℂ} (hM : M ∈ goodSet l) :
    ∃ D : Matrix n n ℂ →L[ℂ] ℂ, HasFDerivAt (psiInt l c) D M ∧
      ∀ Y, D Y = ∫ k, fderiv ℂ l.dsCoeff (M * kmat k) (Y * kmat k) * c k ∂haarK ε := by
  have hι : Continuous fun k : maxCompactU ε => (kmat k, c k) := by fun_prop
  obtain ⟨D, hD, hDY⟩ := hasFDerivAt_integral_family (haarK ε) hι
    (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => l.dsCoeff (q.1 * q.2.1) * q.2.2) (p := M) (fun k => by
      have h1 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1) (M, (kmat k, c k)) := by
        fun_prop
      have h2 : AnalyticAt ℂ l.dsCoeff ((fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1)
          (M, (kmat k, c k))) := hM k
      have h3 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => l.dsCoeff (q.1 * q.2.1))
          (M, (kmat k, c k)) :=
        AnalyticAt.comp (g := l.dsCoeff) (f := fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.1 * q.2.1) h2 h1
      have h4 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.2.2) (M, (kmat k, c k)) := by
        fun_prop
      exact h3.mul h4)
  refine ⟨D, hD, fun Y => ?_⟩
  rw [hDY]
  congr 1
  funext k
  have h1 : HasFDerivAt (fun x : Matrix n n ℂ => x * kmat k)
      ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (kmat k)) M :=
    (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (kmat k) |>.hasFDerivAt
  have h2 := ((hM k).differentiableAt.hasFDerivAt.comp M h1).mul_const (c k)
  show fderiv ℂ (fun y => (l.dsCoeff ∘ fun x => x * kmat k) y * c k) M Y = _
  rw [h2.fderiv]
  simp [mul_comm]

end Good


/-! ## Coefficients orthogonal to `ψ` -/

section Kills

variable (l : HCParam ε)

/-- **`c` kills `ψ`**: it is continuous, and `∫_K conj(c(k)) ψ(x k b) dk = 0` for all `x, b ∈ U(J)`. -/
def Kills (c : maxCompactU ε → ℂ) : Prop :=
  Continuous c ∧ ∀ x b : USign ε, ∫ k, conj (c k) * l.dsCoeff ↑↑(x * ↑k * b) ∂haarK ε = 0

theorem integrable_on_K {f : maxCompactU ε → ℂ} (hf : Continuous f) : Integrable f (haarK ε) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem det_kmat_ne_zero (k : maxCompactU ε) : (kmat k).det ≠ 0 := k.1.1.det_ne_zero

theorem continuous_dsCoeff_mul (x b : USign ε) :
    Continuous fun k : maxCompactU ε => l.dsCoeff ↑↑(x * ↑k * b) := by
  fun_prop

/-- The coefficients killing `ψ` form a complex vector space. -/
def killsSubmodule : Submodule ℂ (maxCompactU ε → ℂ) where
  carrier := {c | Kills l c}
  add_mem' := by
    rintro c c' ⟨hc, h⟩ ⟨hc', h'⟩
    refine ⟨hc.add hc', fun x b => ?_⟩
    have hI : Integrable (fun k => conj (c k) * l.dsCoeff ↑↑(x * ↑k * b)) (haarK ε) :=
      integrable_on_K ((Complex.continuous_conj.comp hc).mul (continuous_dsCoeff_mul l x b))
    have hI' : Integrable (fun k => conj (c' k) * l.dsCoeff ↑↑(x * ↑k * b)) (haarK ε) :=
      integrable_on_K ((Complex.continuous_conj.comp hc').mul (continuous_dsCoeff_mul l x b))
    have e : ∀ k, conj ((c + c') k) * l.dsCoeff ↑↑(x * ↑k * b) =
        conj (c k) * l.dsCoeff ↑↑(x * ↑k * b) + conj (c' k) * l.dsCoeff ↑↑(x * ↑k * b) := fun k => by
      simp only [Pi.add_apply, map_add, add_mul]
    simp_rw [e]
    rw [integral_add hI hI', h, h', add_zero]
  zero_mem' := ⟨continuous_const, fun x b => by simp⟩
  smul_mem' := by
    rintro a c ⟨hc, h⟩
    refine ⟨continuous_const.mul hc, fun x b => ?_⟩
    have e : ∀ k, conj ((a • c) k) * l.dsCoeff ↑↑(x * ↑k * b) =
        conj a * (conj (c k) * l.dsCoeff ↑↑(x * ↑k * b)) := fun k => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    simp_rw [e]
    rw [integral_const_mul, h x b, mul_zero]

theorem mem_killsSubmodule {c : maxCompactU ε → ℂ} : c ∈ killsSubmodule l ↔ Kills l c := Iff.rfl

/-- **Kills is invariant under two-sided translations** by `K`. -/
theorem Kills.translate {c : maxCompactU ε → ℂ} (hc : Kills l c) (k₁ k₂ : maxCompactU ε) :
    Kills l (fun k => c (k₁ * k * k₂)) := by
  refine ⟨hc.1.comp (by fun_prop), fun x b => ?_⟩
  let y : USign ε := x * ((k₁⁻¹ : maxCompactU ε) : USign ε)
  let b' : USign ε := ((k₂⁻¹ : maxCompactU ε) : USign ε) * b
  let F : maxCompactU ε → ℂ := fun k => conj (c k) * l.dsCoeff ↑↑(y * ↑k * b')
  have e : ∫ k, F k ∂haarK ε = 0 := hc.2 y b'
  have hfun : (fun k => conj (c (k₁ * k * k₂)) * l.dsCoeff ↑↑(x * ↑k * b)) = fun k => F (k₁ * (k * k₂)) := by
    funext k
    have hk : y * ↑(k₁ * (k * k₂)) * b' = x * ↑k * b := by
      simp only [y, b', Subgroup.coe_mul, Subgroup.coe_inv]
      group
    simp only [F, hk, mul_assoc k₁]
  rw [hfun, integral_mul_right_eq_self (fun k => F (k₁ * k)) k₂, integral_mul_left_eq_self F k₁]
  exact e

/-- **The `K`-type lemma**: `m_ν` kills `ψ` if `ν` is `K`-dominant, `ν ≠ Λ` and `ν − Λ` lies outside the cone. -/
theorem kills_weightMinors {h : ℝ} (hg : l.HasGap h) {ν : n → ℤ} (hν : IsKDominant ε (-l) ν)
    (hne : ν ≠ l.lowestKType) (hz : ν - l.lowestKType ∉ l.rootCone) :
    Kills l (fun k => weightMinors ν (kmat k)) := by
  refine ⟨by fun_prop (disch := exact det_kmat_ne_zero), fun x b => ?_⟩
  rw [integral_conj_weightMinors_mul_dsCoeff hg x b hν (Or.inr hz), ite_eq_right_iff.2 (fun h => absurd h hne)]

/-- **Kills passes to right derivatives**: if `c` kills `ψ`, then `∫_K conj(c(k)) dψ(x k)(x k Y) dk = 0` for every
`x ∈ U(J)` and every complex matrix `Y`. -/
theorem Kills.deriv {c : maxCompactU ε → ℂ} (hc : Kills l c) (x : USign ε) (Y : Matrix n n ℂ) :
    ∫ k, conj (c k) * fderiv ℂ l.dsCoeff (x.1.1 * kmat k) (x.1.1 * kmat k * Y) ∂haarK ε = 0 := by
  have hι : Continuous fun k : maxCompactU ε => (kmat k, conj (c k)) := by
    have := hc.1; fun_prop
  have han : ∀ k : maxCompactU ε, AnalyticAt ℂ l.dsCoeff (x.1.1 * kmat k) := fun k =>
    l.analyticAt_dsCoeff (x * k.1)
  obtain ⟨D, hD, hDY⟩ := hasFDerivAt_integral_family (haarK ε) hι
    (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.2.2 * l.dsCoeff (x.1.1 * q.2.1 * q.1)) (p := 1) (fun k => by
      have h1 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => x.1.1 * q.2.1 * q.1)
          (1, (kmat k, conj (c k))) := by fun_prop
      have h2 : AnalyticAt ℂ l.dsCoeff ((fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => x.1.1 * q.2.1 * q.1)
          (1, (kmat k, conj (c k)))) := by
        simp only [mul_one]; exact han k
      have h3 := AnalyticAt.comp (g := l.dsCoeff)
        (f := fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => x.1.1 * q.2.1 * q.1) h2 h1
      have h4 : AnalyticAt ℂ (fun q : Matrix n n ℂ × (Matrix n n ℂ × ℂ) => q.2.2) (1, (kmat k, conj (c k))) := by
        fun_prop
      exact h4.mul h3)
  -- `D` vanishes on the Lie algebra
  have hlie : ∀ Z : unitaryLie (signMatrix ε), D Z = 0 := by
    intro Z
    have hγ := hasDerivAt_expU Z 1 0
    have hγ0 : ((1 * expU ((0 : ℝ) • Z) : USign ε) : Matrix n n ℂ) = 1 := by simp
    have hcomp := (hD.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
    have hzero : ∀ t : ℝ, (fun x_1 => ∫ k, (x_1, kmat k, conj (c k)).2.2 *
        l.dsCoeff (x.1.1 * (x_1, kmat k, conj (c k)).2.1 * (x_1, kmat k, conj (c k)).1) ∂haarK ε)
        (((1 * expU (t • Z) : USign ε) : Matrix n n ℂ)) = 0 := fun t => hc.2 x (1 * expU (t • Z))
    have h0 := hcomp.unique (by
      have : (fun t : ℝ => (fun x_1 => ∫ k, (x_1, kmat k, conj (c k)).2.2 *
          l.dsCoeff (x.1.1 * (x_1, kmat k, conj (c k)).2.1 * (x_1, kmat k, conj (c k)).1) ∂haarK ε)
          (((1 * expU (t • Z) : USign ε) : Matrix n n ℂ))) = fun _ => 0 := funext hzero
      rw [Function.comp_def, this]; exact hasDerivAt_const _ _)
    have e : ((fun t : ℝ => ((1 * expU (t • Z) : USign ε) : Matrix n n ℂ)) 0) = 1 := hγ0
    rw [e, one_mul] at h0
    exact h0
  have hDall : D Y = 0 := by
    rw [eq_unitaryLiePart_add_I_smul ε Y, map_add, map_smul, hlie, hlie, smul_zero, add_zero]
  rw [hDY] at hDall
  rw [← hDall]
  congr 1
  funext k
  have h1 : HasFDerivAt (fun b : Matrix n n ℂ => x.1.1 * kmat k * b)
      ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)) (x.1.1 * kmat k)) 1 :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)) (x.1.1 * kmat k)).hasFDerivAt
  have h2 : HasFDerivAt l.dsCoeff (fderiv ℂ l.dsCoeff (x.1.1 * kmat k)) ((fun b : Matrix n n ℂ => x.1.1 * kmat k * b) 1) := by
    simp only [mul_one]; exact (han k).differentiableAt.hasFDerivAt
  have h3 := (h2.comp 1 h1).const_mul (conj (c k))
  show _ = fderiv ℂ (fun b => conj (c k) * (l.dsCoeff ∘ fun b : Matrix n n ℂ => x.1.1 * kmat k * b) b) 1 Y
  rw [h3.fderiv]
  simp

end Kills

end TheoryLayer.Proofs.DiscreteSeries.Psi
