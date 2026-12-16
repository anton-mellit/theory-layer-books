import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Glue
import TheoryLayer.Proofs.DiscreteSeries.Function

/-!
# The vanishing of the components of the derivative tensors (Mathlib only, with the book's pairs)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Equations`. Let `K` be block diagonal for
`n ≃ α ⊕ β`, `ρ(k) = ρ_A(k) ⊗ ρ_B(k)`, and `D_k = dψ(g k)`. The derivative tensor `H₊` has the entries
`H((a,i),(b,j)) = ∫_K conj(D_k(g E_{i j̄} k)) (ρ(k) w)_{(a,b)} dk`. Writing `E_{i j̄} k = k (k* E_{i j̄} k)` and
expanding `k* E_{i j̄} k` in the elementary matrices, the integrand is `P(k) u(k)` with `P(k)` the action of `k` on
`(A ⊗ V_p) ⊗ (B ⊗ V_q*)` and `u(k)_{((a,i),(b,j))} = conj(D_k(g k E_{i j̄})) w_{(a,b)}` (`integrand_plus`). For an
intertwiner `φ` to a representation `σ` whose coefficients all kill `ψ`, `φ H₊ = ∫ σ(k) φ u(k) dk` is a combination of
integrals `∫ σ(k)_{xy} conj(D_k(g k Y)) dk = 0` (`Psi.Kills.deriv`). The same for `H₋`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Vanish

open TheoryLayer.Sets (Pair)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat Kills)
open MeasureTheory ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {n α β : Type} [Fintype n] [Fintype α] [Fintype β]
  (e : α ⊕ β ≃ n)

/-- The elementary matrix `E_{i j̄}`. -/
def Ep (i : α) (j : β) : Matrix n n ℂ := single (e (Sum.inl i)) (e (Sum.inr j)) 1

/-- The elementary matrix `E_{j̄ i}`. -/
def Em (i : α) (j : β) : Matrix n n ℂ := single (e (Sum.inr j)) (e (Sum.inl i)) 1

theorem sum_single_aux (a b c : n) (K : Matrix n n ℂ) (f : n → ℂ) :
    ∑ x, (∑ y, if a = y ∧ b = x then f y else 0) * K x c = f a * K b c := by
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- **`E_{i j̄} k = k Σ conj(k_p(i,i')) k_q(j,j') E_{i' j̄'}`** for `k` block diagonal and unitary. -/
theorem Ep_mul (K : Matrix n n ℂ) (hK : IsBlockDiag e K) (hu : K * star K = 1) (i : α) (j : β) :
    Ep e i j * K = K * ∑ i', ∑ j', (conj (blk₁ e K i i') * blk₂ e K j j') • Ep e i' j' := by
  have h1 : Ep e i j * K = K * (star K * Ep e i j * K) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [h1]
  congr 1
  ext r s
  obtain ⟨x, rfl⟩ := e.surjective r
  obtain ⟨y, rfl⟩ := e.surjective s
  simp only [Matrix.mul_apply, Ep, Matrix.single_apply, star_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  rw [sum_single_aux]
  rcases x with i0 | j0 <;> rcases y with i1 | j1
  · simp [(hK _ _).2]
  · simp [blk₁, blk₂, ite_and]
  · simp [(hK _ _).1]
  · simp [(hK _ _).1]


/-- **`E_{j̄ i} k = k Σ conj(k_q(j,j')) k_p(i,i') E_{j̄' i'}`** for `k` block diagonal and unitary. -/
theorem Em_mul (K : Matrix n n ℂ) (hK : IsBlockDiag e K) (hu : K * star K = 1) (i : α) (j : β) :
    Em e i j * K = K * ∑ i', ∑ j', (conj (blk₂ e K j j') * blk₁ e K i i') • Em e i' j' := by
  have h1 : Em e i j * K = K * (star K * Em e i j * K) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [h1]
  congr 1
  ext r s
  obtain ⟨x, rfl⟩ := e.surjective r
  obtain ⟨y, rfl⟩ := e.surjective s
  simp only [Matrix.mul_apply, Em, Matrix.single_apply, star_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  rw [sum_single_aux]
  rcases x with i0 | j0 <;> rcases y with i1 | j1
  · simp [(hK i0 j).2]
  · simp [(hK i0 j).2]
  · simp [blk₁, blk₂, ite_and]
  · simp [(hK i j1).1]

/-! ## The integrands -/

section Integrand

variable {JA JB : Type} [Fintype JA] [Fintype JB] [Fintype (Pair JA JB)] [Fintype (Pair JA α)]
  [Fintype (Pair JB β)] [Fintype (Pair (Pair JA α) (Pair JB β))]

/-- The action of `k` on `(A ⊗ V_p) ⊗ (B ⊗ V_q*)`. -/
def plusM (RA : Matrix JA JA ℂ) (RB : Matrix JB JB ℂ) (K : Matrix n n ℂ) :
    Matrix (Pair (Pair JA α) (Pair JB β)) (Pair (Pair JA α) (Pair JB β)) ℂ :=
  kronC (kronC RA (blk₁ e K)) (kronC RB ((blk₂ e K).map conj))

/-- The action of `k` on `(A ⊗ V_p*) ⊗ (B ⊗ V_q)`. -/
def minusM (RA : Matrix JA JA ℂ) (RB : Matrix JB JB ℂ) (K : Matrix n n ℂ) :
    Matrix (Pair (Pair JA α) (Pair JB β)) (Pair (Pair JA α) (Pair JB β)) ℂ :=
  kronC (kronC RA ((blk₁ e K).map conj)) (kronC RB (blk₂ e K))

/-- **The integrand of `H₊` is `P(k) u(k)`.** -/
theorem integrand_plus (RA : Matrix JA JA ℂ) (RB : Matrix JB JB ℂ) (K G : Matrix n n ℂ) (hK : IsBlockDiag e K)
    (hu : K * star K = 1) (D : Matrix n n ℂ →L[ℂ] ℂ) (w : Pair JA JB → ℂ) :
    (fun x : Pair (Pair JA α) (Pair JB β) => conj (D (G * Ep e x.fst.snd x.snd.snd * K)) *
      (kronC RA RB *ᵥ w) ⟨x.fst.fst, x.snd.fst⟩) =
    plusM e RA RB K *ᵥ fun x => conj (D (G * K * Ep e x.fst.snd x.snd.snd)) * w ⟨x.fst.fst, x.snd.fst⟩ := by
  funext x
  rcases x with ⟨⟨a, i⟩, ⟨b, j⟩⟩
  simp only
  rw [Matrix.mul_assoc G, Ep_mul e K hK hu, ← Matrix.mul_assoc, Matrix.mul_sum]
  simp only [Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul, smul_eq_mul, map_mul, Complex.conj_conj]
  simp only [mulVec, dotProduct, plusM, kronC, sum_pair, Matrix.map_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **The integrand of `H₋` is `P(k) u(k)`.** -/
theorem integrand_minus (RA : Matrix JA JA ℂ) (RB : Matrix JB JB ℂ) (K G : Matrix n n ℂ) (hK : IsBlockDiag e K)
    (hu : K * star K = 1) (D : Matrix n n ℂ →L[ℂ] ℂ) (w : Pair JA JB → ℂ) :
    (fun x : Pair (Pair JA α) (Pair JB β) => conj (D (G * Em e x.fst.snd x.snd.snd * K)) *
      (kronC RA RB *ᵥ w) ⟨x.fst.fst, x.snd.fst⟩) =
    minusM e RA RB K *ᵥ fun x => conj (D (G * K * Em e x.fst.snd x.snd.snd)) * w ⟨x.fst.fst, x.snd.fst⟩ := by
  funext x
  rcases x with ⟨⟨a, i⟩, ⟨b, j⟩⟩
  simp only
  rw [Matrix.mul_assoc G, Em_mul e K hK hu, ← Matrix.mul_assoc, Matrix.mul_sum]
  simp only [Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul, smul_eq_mul, map_mul, Complex.conj_conj]
  simp only [mulVec, dotProduct, minusM, kronC, sum_pair, Matrix.map_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

end Integrand


/-! ## The vanishing -/

section Vanishing

variable {ε : n → ℤˣ} (l : HCParam ε)

theorem continuous_fderiv_kmat (g : USign ε) :
    Continuous fun k : maxCompactU ε => fderiv ℂ l.dsCoeff (g.1.1 * kmat k) := by
  have hW : IsOpen {x | AnalyticAt ℂ l.dsCoeff x} := isOpen_analyticAt ℂ _
  have hcd : ContDiffOn ℂ ⊤ l.dsCoeff {x | AnalyticAt ℂ l.dsCoeff x} := fun x hx =>
    (hx.contDiffAt (n := ⊤)).contDiffWithinAt
  have hcont := hcd.continuousOn_fderiv_of_isOpen hW (by simp)
  exact hcont.comp_continuous (by fun_prop) (fun k => Psi.mem_goodSet l g k)

/-- **The vanishing**: if `φ P(k) = σ(k) φ`, all coefficients of `σ` kill `ψ`, and the integrand of `H` is
`P(k) u(k)` with `u(k)_x = conj(dψ(g k)(g k Y_x)) W_x`, then `φ ∫ H = 0`. -/
theorem vanish_general {V JW : Type} [Fintype V] [Fintype JW] (σ : maxCompactU ε → Matrix JW JW ℂ)
    (hσ : ∀ x y, Kills l (fun k => σ k x y)) (Pk : maxCompactU ε → Matrix V V ℂ) (φ : Matrix JW V ℂ)
    (hφ : ∀ k, φ * Pk k = σ k * φ) (g : USign ε) (Y : V → Matrix n n ℂ) (W : V → ℂ)
    (h : V → maxCompactU ε → ℂ) (hint : ∀ x, Integrable (h x) (haarK ε))
    (hh : ∀ k, (fun x => h x k) =
      Pk k *ᵥ fun x => conj (fderiv ℂ l.dsCoeff (g.1.1 * kmat k) (g.1.1 * kmat k * Y x)) * W x) :
    φ *ᵥ (fun x => ∫ k, h x k ∂haarK ε) = 0 := by
  funext z
  have hD : ∀ x, Continuous fun k : maxCompactU ε =>
      fderiv ℂ l.dsCoeff (g.1.1 * kmat k) (g.1.1 * kmat k * Y x) := fun x =>
    (continuous_fderiv_kmat l g).clm_apply (by fun_prop)
  have e1 : (φ *ᵥ fun x => ∫ k, h x k ∂haarK ε) z = ∫ k, (φ *ᵥ fun x => h x k) z ∂haarK ε := by
    simp only [mulVec, dotProduct]
    rw [integral_finsetSum _ (fun x _ => (hint x).const_mul _)]
    simp_rw [integral_const_mul]
  have e2 : ∀ k, (φ *ᵥ fun x => h x k) z = ∑ y, ∑ x, (φ y x * W x) *
      (σ k z y * conj (fderiv ℂ l.dsCoeff (g.1.1 * kmat k) (g.1.1 * kmat k * Y x))) := by
    intro k
    rw [hh k, mulVec_mulVec, hφ k, ← mulVec_mulVec]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e1]
  simp_rw [e2]
  have hI : ∀ y x, Integrable (fun k => (φ y x * W x) *
      (σ k z y * conj (fderiv ℂ l.dsCoeff (g.1.1 * kmat k) (g.1.1 * kmat k * Y x)))) (haarK ε) := fun y x =>
    Psi.integrable_on_K (continuous_const.mul ((hσ z y).1.mul (Complex.continuous_conj.comp (hD x))))
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hI y x))]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [integral_finsetSum _ (fun x _ => hI y x)]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [integral_const_mul]
  have h0 := Psi.Kills.deriv l (hσ z y) g (Y x)
  have h1 : ∫ k, σ k z y * conj (fderiv ℂ l.dsCoeff (g.1.1 * kmat k) (g.1.1 * kmat k * Y x)) ∂haarK ε =
      conj (∫ k, conj (σ k z y) * fderiv ℂ l.dsCoeff (g.1.1 * kmat k) (g.1.1 * kmat k * Y x) ∂haarK ε) := by
    rw [← integral_conj]
    congr 1
    funext k
    simp
  rw [h1, h0, map_zero, mul_zero]

end Vanishing

end TheoryLayer.Proofs.DiscreteSeries.Vanish
