import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.HolCasimir
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Calculus
import TheoryLayer.Proofs.DiscreteSeries.Equations

/-!
# The Casimir eigenvalue of the reference solution

Untrusted proof code. The reference solution is the function of the existence proof,
`fB(g) = ∫_K conj(ψ(g k)) τ(k) w dk` on `U(p,q)` (`Construction.fB`), for a parameter `l = 2λ` with a gap:
`Ω fB = c(λ) fB` for the Casimir operator `Ω = Σ_{r,s} R_{E_rs} R_{E_sr}` of the book (complexified right
derivatives) and `c(λ) = l.casimirValue` (`casimir_fB`).

* **Conjugates of holomorphic functions** (`isComplexRightDerivative_cj`). Let `Φ_v` be functions of a complex
  matrix, analytic on an open set which contains the group `G`, and `F(M)_v = conj(Φ_v(M))` (`cj Φ`). For
  `Z = A + i B` with `A`, `B` in the Lie algebra, the complexified right derivative of the restriction of `F` to `G`
  is the restriction of `M ↦ conj(dΦ_v(M)(M (A − i B)))`: the conjugate of the holomorphic right derivative
  `hrd (A − i B) Φ_v`. For `U(p,q)`, `A − i B = θ(Z) = −J Z* J` (`isComplexRightDerivative_cj_theta`), and
  `θ(E_rs) = −ε_r ε_s E_sr` (`theta_single_eq`).
* **The Casimir operator** (`casimir_fB`). The coordinates of `fB` are the conjugates of
  `Φ_v(M) = ∫_K ψ(M k) conj((τ(k) w)_v) dk` (`Phi`). So `R_{E_rs} R_{E_sr} fB` is the conjugate of
  `hrd (θ E_rs) (hrd (θ E_sr) Φ_v) = (ε_r ε_s)² hrd E_sr (hrd E_rs Φ_v)`, the sum over `r, s` is the conjugate of the
  holomorphic Casimir operator `hcas Φ_v`, and `hcas Φ_v = c(λ) Φ_v` on the group (`hcas_psiInt_eq` of
  `HolCasimir.lean`, from `casimir_dsCoeffSmooth` of the compact edition); `c(λ)` is real.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul)
open TheoryLayer.HighestWeight (Index Un IsRepresentationOfUn elementary)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsComplexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix)
open TheoryLayer.Proofs.LieAlgebra (toMatrix_add toMatrix_smul complexHom_add complexHom_mul complexHom_imag)
open TheoryLayer.Proofs.Representations (complexEquiv)
open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Construction
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat psiInt goodSet isOpen_goodSet analyticAt_psiInt)
open TheoryLayer.Proofs.DiscreteSeries.Smooth (ofF complexHom_ofF isRightDerivative_ofF)
open ComplexConjugate Matrix Matrix.Norms.L2Operator
open scoped ContDiff

set_option linter.unusedSectionVars false

/-! ## Conjugates of holomorphic functions -/

section Conj

variable [TheoryLayer.LieAlgebra.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I]
  [DecidableEq I] {J : Type} [Fintype J] {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G)
  {Ω : Set (Matrix I I ℂ)} {Φ : J → Matrix I I ℂ → ℂ}

/-- The vector-valued function `M ↦ (conj(Φ_v(M)))_v`. -/
def cj (Φ : J → Matrix I I ℂ → ℂ) : Matrix I I ℂ → J → ℂ := fun M v => conj (Φ v M)

/-- The real derivative of the conjugate of an analytic function. -/
theorem fderiv_cj {M : Matrix I I ℂ} (hΦ : ∀ v, AnalyticAt ℂ (Φ v) M) (Y : Matrix I I ℂ) (v : J) :
    fderiv ℝ (cj Φ) M Y v = conj (fderiv ℂ (Φ v) M Y) := by
  have hF : HasFDerivAt (cj Φ) (ContinuousLinearMap.pi fun v =>
      (Complex.conjCLE.toContinuousLinearMap).comp ((fderiv ℂ (Φ v) M).restrictScalars ℝ)) M := by
    rw [hasFDerivAt_pi]
    intro v
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp M
      ((hΦ v).differentiableAt.hasFDerivAt.restrictScalars ℝ)
  rw [hF.fderiv]
  rfl

theorem contDiffOn_cj (hΦ : ∀ v, ∀ M ∈ Ω, AnalyticAt ℂ (Φ v) M) : ContDiffOn ℝ ∞ (cj Φ) Ω := by
  rw [contDiffOn_pi]
  intro v M hM
  have h1 : ContDiffAt ℂ ∞ (Φ v) M := (hΦ v M hM).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (Φ v) M := h1.restrict_scalars ℝ
  exact ((Complex.conjCLE.contDiff.contDiffAt).comp M h2).contDiffWithinAt

/-- **The complexified right derivative of the conjugate of a holomorphic function**, at `Z = A + i B`: the
conjugate of the holomorphic right derivative in the direction `A − i B`. -/
theorem isComplexRightDerivative_cj (hΩ : IsOpen Ω) (hΦ : ∀ v, ∀ M ∈ Ω, AnalyticAt ℂ (Φ v) M)
    (hGΩ : ∀ g : Elem G, toMatrix N g.val ∈ Ω) (Z A B : I → I → N.C) (hA : lieAlgebra G A)
    (hB : lieAlgebra G B) (hZ : Z = add A (smul (imag N) B)) :
    IsComplexRightDerivative hG (ofF (cj Φ)) Z
      (ofF (cj fun v => hrd (toMatrix N A - Complex.I • toMatrix N B) (Φ v))) := by
  have hF := contDiffOn_cj hΦ
  refine ⟨A, hA, B, hB, _, _, hZ, isRightDerivative_ofF hG hΩ hF hGΩ A hA,
    isRightDerivative_ofF hG hΩ hF hGΩ B hB, ?_⟩
  funext g a
  apply (complexEquiv N).injective
  show complexHom N _ = complexHom N (Arithmetic.add _ (Arithmetic.mul _ _))
  rw [complexHom_add, complexHom_mul, complexHom_imag, complexHom_ofF, complexHom_ofF, complexHom_ofF,
    fderiv_cj fun v => hΦ v _ (hGΩ g), fderiv_cj fun v => hΦ v _ (hGΩ g)]
  simp only [cj, hrd, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, map_mul, Complex.conj_I]
  ring

end Conj

/-! ## The group `U(p,q)` -/

section UPQ

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hG : IsMatrixGroup (unitaryPQ N p q))
  (hR : IsRealForm (unitaryPQ N p q))

include hR in
/-- **The complexified right derivative of the conjugate of a holomorphic function on `U(p,q)`**, at `Z`: the
conjugate of the holomorphic right derivative in the direction `θ(Z) = −J Z* J`. -/
theorem isComplexRightDerivative_cj_theta {J : Type} [Fintype J] {Ω : Set (Matrix (Idx N p q) (Idx N p q) ℂ)}
    {Φ : J → Matrix (Idx N p q) (Idx N p q) ℂ → ℂ} (hΩ : IsOpen Ω) (hΦ : ∀ v, ∀ M ∈ Ω, AnalyticAt ℂ (Φ v) M)
    (hGΩ : ∀ g : Elem (unitaryPQ N p q), toMatrix N g.val ∈ Ω) (Z : Idx N p q → Idx N p q → N.C) :
    IsComplexRightDerivative hG (ofF (cj Φ)) Z
      (ofF (cj fun v => hrd (theta (signM N p q) (toMatrix N Z)) (Φ v))) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hZ⟩ := hR.1 Z
  have hZ' : toMatrix N Z = toMatrix N A₀ + Complex.I • toMatrix N B₀ := by
    rw [hZ, toMatrix_add, toMatrix_smul, complexHom_imag]
  rw [← Equations.theta_eq ((lieAlgebra_unitaryPQ_iff A₀).1 hA₀) ((lieAlgebra_unitaryPQ_iff B₀).1 hB₀) hZ']
  exact isComplexRightDerivative_cj hG hΩ hΦ hGΩ Z A₀ B₀ hA₀ hB₀ hZ

/-- **`θ(E_rs) = −ε_r ε_s E_sr`.** -/
theorem theta_single_eq (r s : Idx N p q) :
    theta (signM N p q) (Matrix.single r s 1) =
      (-(((sgn p q r : ℤ) : ℂ) * ((sgn p q s : ℤ) : ℂ))) • Matrix.single s r 1 := by
  rw [← signMatrix_sgn]
  ext x y
  simp only [theta, _root_.signMatrix, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.star_apply, Matrix.single_apply, Matrix.smul_apply]
  by_cases hx : s = x <;> by_cases hy : r = y
  · subst hx hy
    simp
    ring
  · simp [hx, hy]
  · simp [hx]
  · simp [hx]

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] in
theorem sgn_mul_self (r : Idx N p q) : ((sgn p q r : ℤ) : ℂ) * ((sgn p q r : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (sgn p q r) with h | h <;> simp [h]

/-! ## The reference solution -/

variable (hp : 0 < p) (hq : 0 < q) {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C) (hA : IsRepresentationOfUn A)
  (hB : IsRepresentationOfUn B) (l : HCParam (sgn p q))

/-- **The holomorphic functions `Φ_v(M) = ∫_K ψ(M k) conj((τ(k) w)_v) dk`**: the coordinates of `fB` are their
conjugates. -/
def Phi (w : Pair JA JB → ℂ) (v : Pair JA JB) : Matrix (Idx N p q) (Idx N p q) ℂ → ℂ :=
  psiInt l fun k => conj ((tau hp hq A B k *ᵥ w) v)

/-- The reference solution is the restriction of the conjugates of the functions `Φ_v`. -/
theorem fB_eq (w : Pair JA JB → ℂ) : fB hp hq A B l w = ofF (cj (Phi hp hq A B l w)) := rfl

include hA hB in
theorem continuous_coef (w : Pair JA JB → ℂ) (v : Pair JA JB) :
    Continuous fun k : maxCompactU (sgn p q) => conj ((tau hp hq A B k *ᵥ w) v) :=
  Complex.continuous_conj.comp ((continuous_apply v).comp
    ((continuous_tau hp hq A B hA hB).matrix_mulVec continuous_const))

include hA hB hR in
/-- **The Casimir eigenvalue of the reference solution.** For a parameter `l = 2λ` with a gap, a vector `w` and
`f₀ = fB hp hq A B l w`: for all families `D₁ r s = R_{E_sr} f₀`, `D₂ r s = R_{E_rs} D₁ r s` of complexified right
derivatives, `Σ_{r,s} D₂ r s = c(λ) f₀` with `c(λ) = l.casimirValue`. -/
theorem casimir_fB {h : ℝ} [hg : l.HasGap h] (w : Pair JA JB → ℂ) (hc : IsClosedMatrix (unitaryPQ N p q))
    (D₁ D₂ : Idx N p q → Idx N p q → Elem (unitaryPQ N p q) → Pair JA JB → N.C)
    (h₁ : ∀ r s, IsComplexRightDerivative hG (fB hp hq A B l w) (elementary s r) (D₁ r s))
    (h₂ : ∀ r s, IsComplexRightDerivative hG (D₁ r s) (elementary r s) (D₂ r s))
    (g : Elem (unitaryPQ N p q)) (x : Pair JA JB) :
    ∑ r, ∑ s, complexHom N (D₂ r s g x) = (l.casimirValue : ℂ) * complexHom N (fB hp hq A B l w g x) := by
  have hΦ : ∀ v, ∀ M ∈ goodSet l, AnalyticAt ℂ (Phi hp hq A B l w v) M := fun v M hM =>
    analyticAt_psiInt l (continuous_coef hp hq A B hA hB w v) hM
  have hGΩ : ∀ g : Elem (unitaryPQ N p q), toMatrix N g.val ∈ goodSet l := mem_goodSet_toMatrix l
  -- the first derivatives
  have e₁ : ∀ r s, D₁ r s = ofF (cj fun v =>
      hrd (theta (signM N p q) (toMatrix N (elementary s r))) (Phi hp hq A B l w v)) := fun r s =>
    isComplexRightDerivative_unique hG hc hR (h₁ r s)
      (isComplexRightDerivative_cj_theta hG hR (isOpen_goodSet l) hΦ hGΩ (elementary s r))
  -- the second derivatives
  have e₂ : ∀ r s, D₂ r s = ofF (cj fun v => hrd (theta (signM N p q) (toMatrix N (elementary r s)))
      (hrd (theta (signM N p q) (toMatrix N (elementary s r))) (Phi hp hq A B l w v))) := fun r s =>
    isComplexRightDerivative_unique hG hc hR (h₂ r s) (by
      rw [e₁ r s]
      exact isComplexRightDerivative_cj_theta hG hR (isOpen_goodSet l)
        (fun v M hM => analyticAt_hrd (hΦ v M hM) _) hGΩ (elementary r s))
  have hg0 : toMatrix N g.val ∈ goodSet l := hGΩ g
  have term : ∀ r s, complexHom N (D₂ r s g x) = conj (hrd (Matrix.single s r 1)
      (hrd (Matrix.single r s 1) (Phi hp hq A B l w x)) (toMatrix N g.val)) := by
    intro r s
    rw [e₂ r s, complexHom_ofF]
    simp only [cj]
    rw [Equations.toMatrix_elementary', Equations.toMatrix_elementary', theta_single_eq, theta_single_eq,
      hrd_smul_hrd_smul (hΦ x _ hg0)]
    have e : -(((sgn p q r : ℤ) : ℂ) * ((sgn p q s : ℤ) : ℂ)) * -(((sgn p q s : ℤ) : ℂ) * ((sgn p q r : ℤ) : ℂ)) =
        1 := by
      linear_combination ((sgn p q s : ℤ) : ℂ) * ((sgn p q s : ℤ) : ℂ) * sgn_mul_self r + sgn_mul_self s
    rw [e, one_mul]
  have hsum : ∑ r, ∑ s, hrd (Matrix.single s r 1) (hrd (Matrix.single r s 1) (Phi hp hq A B l w x))
      (toMatrix N g.val) = hcas (Phi hp hq A B l w x) (toMatrix N g.val) := Finset.sum_comm
  simp only [term]
  simp only [← map_sum]
  rw [hsum]
  have key := hcas_psiInt_eq l (continuous_coef hp hq A B hA hB w x) (toUS g)
  rw [toUS_val] at key
  rw [show hcas (Phi hp hq A B l w x) (toMatrix N g.val) = _ from key, fB_eq, complexHom_ofF, map_mul,
    Complex.conj_ofReal]
  rfl

end UPQ

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
