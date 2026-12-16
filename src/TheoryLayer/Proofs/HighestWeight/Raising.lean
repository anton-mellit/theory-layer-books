import Mathlib
import TheoryLayer.Proofs.HighestWeight.Schur

/-!
# The raising operators on the twisted Schur module (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.HighestWeight`, without the books. The twisted Schur matrix
`weylMat κ E` of `HighestWeight/Schur.lean` is a complex differentiable function of the matrix: its entries are
polynomials in the matrix entries (`schur1_entry`), times a power of the determinant (`differentiableAt_weylMat`).
Its derivative `L` at `1` is equivariant under conjugation (`weylDeriv_conj`):
`L(t Z t⁻¹) = R(t) L(Z) R(t)⁻¹` with `R = weylMat κ E`. For diagonal `t` this says that `L(E_{ij})` moves weights
by `e_i − e_j`; since the weights of all tableaux are dominated by the weight of the partition, the column of the
highest tableau of `L(E_{ij})` is zero for `i` before `j` (`weylDeriv_single`).
-/

namespace TheoryLayer.Proofs.HighestWeight

open Matrix Finset PolyRep
open Classical

noncomputable section

variable {I : Type} [Fintype I] (κ : Unit → ℕ → ℕ)

/-- The entries of the Schur matrix are polynomials in the entries of the matrix. -/
theorem schur1_entry (M : Matrix I I ℂ) (a b : Idx I κ) :
    schur1 κ M a b = MvPolynomial.eval (fun x : (Σ _ : Unit, I × I) => M x.2.1 x.2.2)
      (schur κ (fun τ => genericMatrixAt ℂ (fun _ : Unit => I) τ) a b) := by
  rw [map_schur FitsRanks.refl]
  have : (fun τ : Unit => Matrix.of fun x y => MvPolynomial.eval (fun x : (Σ _ : Unit, I × I) => M x.2.1 x.2.2)
      (genericMatrixAt ℂ (fun _ : Unit => I) τ x y)) = fun _ => M := by
    funext τ
    ext x y
    simp [genericMatrixAt]
  rw [this]

/-! ## Differentiability and equivariance

Here matrices carry the elementwise norm (scoped); the statements depend only on the topology. -/

section Analysis

open scoped Matrix.Norms.Elementwise

theorem differentiable_entry (a b : I) : Differentiable ℂ (fun M : Matrix I I ℂ => M a b) := by
  have h : (fun M : Matrix I I ℂ => M a b) = fun M : I → I → ℂ => M a b := rfl
  rw [h]
  fun_prop

theorem differentiable_eval {σ : Type} [Fintype σ] (f : σ → I × I) (P : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun M : Matrix I I ℂ => MvPolynomial.eval (fun x => M (f x).1 (f x).2) P) := by
  simp only [MvPolynomial.eval_eq]
  have := fun x => differentiable_entry (I := I) (f x).1 (f x).2
  fun_prop

theorem differentiable_schur1 : Differentiable ℂ (schur1 κ : Matrix I I ℂ → Matrix (Idx I κ) (Idx I κ) ℂ) := by
  have h : (schur1 κ : Matrix I I ℂ → Matrix (Idx I κ) (Idx I κ) ℂ) = fun M a b =>
      MvPolynomial.eval (fun x : (Σ _ : Unit, I × I) => M x.2.1 x.2.2)
        (schur κ (fun τ => genericMatrixAt ℂ (fun _ : Unit => I) τ) a b) := by
    funext M a b
    exact schur1_entry κ M a b
  rw [h]
  have := fun a b => differentiable_eval (I := I) (fun x : (Σ _ : Unit, I × I) => x.2)
    (schur κ (fun τ => genericMatrixAt ℂ (fun _ : Unit => I) τ) a b)
  exact differentiable_pi.2 fun a => differentiable_pi.2 fun b => this a b

theorem differentiable_det : Differentiable ℂ (fun M : Matrix I I ℂ => M.det) := by
  simp only [Matrix.det_apply]
  have := fun a b => differentiable_entry (I := I) a b
  fun_prop

/-- **The twisted Schur matrix is complex differentiable at `1`.** -/
theorem differentiableAt_weylMat (E : ℤ) : DifferentiableAt ℂ (weylMat κ E) (1 : Matrix I I ℂ) := by
  have h1 : DifferentiableAt ℂ (fun M : Matrix I I ℂ => M.det ^ E) 1 :=
    (differentiable_det 1).zpow (Or.inl (by simp))
  exact h1.smul (differentiable_schur1 κ 1)

/-- The conjugation by `t` as a continuous linear map. -/
def conjCLM {J : Type} [Fintype J] (t t' : Matrix J J ℂ) : Matrix J J ℂ →L[ℂ] Matrix J J ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.mulLeft ℂ t).comp (LinearMap.mulRight ℂ t'))

theorem conjCLM_apply {J : Type} [Fintype J] (t t' M : Matrix J J ℂ) : conjCLM t t' M = t * M * t' := by
  change t * (M * t') = _
  rw [Matrix.mul_assoc]

/-- **Equivariance of the derivative at `1`** of the twisted Schur matrix under conjugation. -/
theorem weylDeriv_conj (E : ℤ) (t t' : Matrix I I ℂ) (h : t * t' = 1) (Z : Matrix I I ℂ) :
    fderiv ℂ (weylMat κ E) 1 (t * Z * t') =
      weylMat κ E t * fderiv ℂ (weylMat κ E) 1 Z * weylMat κ E t' := by
  have hL := (differentiableAt_weylMat (I := I) κ E).hasFDerivAt
  have h1 : HasFDerivAt (fun M => weylMat κ E (conjCLM t t' M))
      ((fderiv ℂ (weylMat κ E) 1).comp (conjCLM t t')) 1 := by
    have hφ := (conjCLM t t').hasFDerivAt (x := (1 : Matrix I I ℂ))
    have hL' : HasFDerivAt (weylMat κ E) (fderiv ℂ (weylMat κ E) 1) (conjCLM t t' 1) := by
      rw [show conjCLM t t' 1 = 1 by rw [conjCLM_apply, Matrix.mul_one, h]]
      exact hL
    exact hL'.comp 1 hφ
  have h2 : HasFDerivAt (fun M => conjCLM (weylMat κ E t) (weylMat κ E t') (weylMat κ E M))
      ((conjCLM (weylMat κ E t) (weylMat κ E t')).comp (fderiv ℂ (weylMat κ E) 1)) 1 :=
    (conjCLM _ _).hasFDerivAt.comp 1 hL
  have he : (fun M => weylMat κ E (conjCLM t t' M)) =
      fun M => conjCLM (weylMat κ E t) (weylMat κ E t') (weylMat κ E M) := by
    funext M
    rw [conjCLM_apply, conjCLM_apply, weylMat_mul, weylMat_mul]
  rw [he] at h1
  have h3 := congrArg (fun L : Matrix I I ℂ →L[ℂ] Matrix (Idx I κ) (Idx I κ) ℂ => L Z) (h1.unique h2)
  simpa [conjCLM_apply] using h3

end Analysis

/-- The derivative of the twisted Schur matrix at `1`, for the topology of `Matrix` (without a choice of norm). -/
theorem hasFDerivAt_weylMat (E : ℤ) :
    HasFDerivAt (weylMat κ E) (fderiv ℂ (weylMat κ E) 1) (1 : Matrix I I ℂ) := by
  open scoped Matrix.Norms.Elementwise in
  exact (differentiableAt_weylMat (I := I) κ E).hasFDerivAt

/-! ## The raising operators -/

/-- **The raising operators kill the highest vector**: the column `l` of the derivative of the twisted Schur
matrix at `E_{ij}`, `i < j`, is zero, for the tableau `l` of the weight of the partition. -/
theorem weylDeriv_single (E : ℤ) (e : I ≃ Fin (Fintype.card I)) (l : Idx I κ)
    (hl : ∀ a, tableauWeight l () a = part I κ (e a)) (i j : I) (hij : e i < e j) (k : Idx I κ) :
    fderiv ℂ (weylMat κ E) 1 (Matrix.single i j 1) k l = 0 := by
  by_contra hD
  have key : ∀ b, (if b = i then 1 else 0) + tableauWeight l () b =
      (if b = j then 1 else 0) + tableauWeight k () b := by
    intro b
    let x : I → ℂ := fun a => if a = b then 2 else 1
    let x' : I → ℂ := fun a => if a = b then 2⁻¹ else 1
    have ht : diagonal x * diagonal x' = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext a
      by_cases ha : a = b <;> simp [x, x', ha]
    have h1 := weylDeriv_conj κ E _ _ ht (Matrix.single i j 1)
    have h2 : diagonal x * Matrix.single i j 1 * diagonal x' = (x i * x' j) • Matrix.single i j 1 := by
      ext p q
      simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply, smul_eq_mul]
      by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq]
    rw [h2, map_smul, weylMat_diagonal, weylMat_diagonal] at h1
    have h3 := congrFun (congrFun h1 k) l
    simp only [Matrix.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal] at h3
    have px : ∀ f : I → ℕ, ∏ a, x a ^ f a = 2 ^ f b := by
      intro f
      rw [Finset.prod_eq_single b (fun a _ ha => by simp [x, ha]) (by simp)]
      simp [x]
    have px' : ∀ f : I → ℕ, ∏ a, x' a ^ f a = 2⁻¹ ^ f b := by
      intro f
      rw [Finset.prod_eq_single b (fun a _ ha => by simp [x', ha]) (by simp)]
      simp [x']
    have p1 : ∏ a, x a = 2 := by simpa using px (fun _ => 1)
    have p1' : ∏ a, x' a = 2⁻¹ := by simpa using px' (fun _ => 1)
    rw [px (fun a => tableauWeight k () a), px' (fun a => tableauWeight l () a), p1, p1'] at h3
    have hxi : x i = 2 ^ (if b = i then 1 else 0 : ℕ) := by
      by_cases h : b = i
      · subst h; simp [x]
      · simp [x, h, Ne.symm h]
    have hxj : x' j = 2⁻¹ ^ (if b = j then 1 else 0 : ℕ) := by
      by_cases h : b = j
      · subst h; simp [x']
      · simp [x', h, Ne.symm h]
    rw [hxi, hxj] at h3
    generalize (if b = i then 1 else 0 : ℕ) = ci at h3 ⊢
    generalize (if b = j then 1 else 0 : ℕ) = cj at h3 ⊢
    generalize tableauWeight k () b = wk at h3 ⊢
    generalize tableauWeight l () b = wl at h3 ⊢
    have hE : (2 : ℂ) ^ E * (2⁻¹) ^ E = 1 := by rw [← mul_zpow]; norm_num
    have hinv : ∀ m : ℕ, (2⁻¹ : ℂ) ^ m * 2 ^ m = 1 := by intro m; rw [← mul_pow]; norm_num
    have h4 : (2 : ℂ) ^ ci * 2⁻¹ ^ cj = 2 ^ wk * 2⁻¹ ^ wl := by
      refine mul_right_cancel₀ hD ?_
      rw [h3]
      linear_combination (2 ^ wk * 2⁻¹ ^ wl * (fderiv ℂ (weylMat κ E) 1) (single i j 1) k l) * hE
    have h5 : (2 : ℂ) ^ ci * 2 ^ wl = 2 ^ cj * 2 ^ wk := by
      linear_combination (2 ^ cj * 2 ^ wl : ℂ) * h4 - (2 ^ ci * 2 ^ wl : ℂ) * hinv cj +
        (2 ^ wk * 2 ^ cj : ℂ) * hinv wl
    have h6 : ((2 ^ (ci + wl) : ℕ) : ℂ) = ((2 ^ (cj + wk) : ℕ) : ℂ) := by
      push_cast
      rw [pow_add, pow_add, h5]
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective h6)
  have hr : (e i : ℕ) + 1 ≤ Fintype.card I := (e i).isLt
  have hdom := tableauWeight_dominated κ e k ((e i : ℕ) + 1) hr
  have hsum := Finset.sum_congr (s₁ := Finset.univ.filter fun a => (e a : ℕ) < (e i : ℕ) + 1) rfl
    (fun a _ => key a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hi : i ∈ Finset.univ.filter fun a => (e a : ℕ) < (e i : ℕ) + 1 := by simp
  have hj : j ∉ Finset.univ.filter fun a => (e a : ℕ) < (e i : ℕ) + 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact hij
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsum
  simp only [hi, hj, ↓reduceIte] at hsum
  have hl' : ∑ a with (e a : ℕ) < (e i : ℕ) + 1, tableauWeight l () a =
      ∑ a with (e a : ℕ) < (e i : ℕ) + 1, part I κ (e a) := Finset.sum_congr rfl fun a _ => hl a
  omega

end

end TheoryLayer.Proofs.HighestWeight
