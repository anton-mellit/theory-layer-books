import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Highest
import TheoryLayer.Proofs.FunctionsOnGroups.RightCalculus

/-!
# Complexified right derivatives from right derivatives on a closed monoid of matrices

Untrusted proof code. A helper of `TheoryLayer.Proofs.DiscreteSeries.Rigidity`; it uses only Mathlib, the imported
compact edition and the helper `RightCalculus.lean` (Mathlib only). Let `S` be a closed monoid of matrices containing
`G = U(diag ε)`, whose Lie algebra `lieSet S` contains `𝔤 = 𝔲(diag ε)`, and `ψ` a function of class `C¹` on `S`
(`IsC1`: its right derivatives `R_W ψ` exist and are continuous on `S`, hence additive in `W`).

* `𝔤 ∩ i 𝔤 = 0` (`eq_zero_of_mem_unitaryLie`).
* **`HasRD` from right derivatives** (`hasRD_of_isC1`). If `E_ab = A_ab + i B_ab` with `A_ab`, `B_ab ∈ 𝔤`, and
  `dA_ab = R_{A_ab} ψ`, `dB_ab = R_{B_ab} ψ`, then `dA_ab + i dB_ab` are the complexified right derivatives of
  `ψ|_G` in the sense of `HasRD`: for `Y ∈ 𝔤`, `Y = Σ_ab Y_ab E_ab = Σ (Re Y_ab A_ab − Im Y_ab B_ab) + i Σ (Im Y_ab A_ab
  + Re Y_ab B_ab)` with both sums in `𝔤`, so the second sum vanishes and the first is `Y`; by additivity
  (`IsC1.sum_dir`), `R_Y ψ = Σ (Re Y_ab dA_ab − Im Y_ab dB_ab) = Σ Y_ab (dA_ab + i dB_ab)`.
-/

noncomputable section

open MeasureTheory Filter Topology Matrix
open TheoryLayer.Proofs.FunctionsOnGroups.RightCalculus
open TheoryLayer.Proofs.LieAlgebra (expCurve)

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

set_option linter.unusedSectionVars false

variable {n : Type} [Fintype n] {ε : n → ℤˣ}

/-- **`𝔤 ∩ i 𝔤 = 0`.** -/
theorem eq_zero_of_mem_unitaryLie {X : Matrix n n ℂ} (h1 : X ∈ unitaryLie (signMatrix ε))
    (h2 : Complex.I • X ∈ unitaryLie (signMatrix ε)) : X = 0 := by
  have hI : IsHermInvolution (signMatrix ε) := inferInstance
  have e1 : Xᴴ * signMatrix ε + signMatrix ε * X = 0 := h1
  have e2 : (Complex.I • X)ᴴ * signMatrix ε + signMatrix ε * (Complex.I • X) = 0 := h2
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul] at e2
  have e3 : Xᴴ * signMatrix ε = -(signMatrix ε * X) := eq_neg_of_add_eq_zero_left e1
  rw [e3] at e2
  have e4 : (2 * Complex.I) • (signMatrix ε * X) = 0 := by
    rw [← e2]
    simp only [RCLike.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
    rw [two_mul, add_smul]
  have e5 : signMatrix ε * X = 0 :=
    (smul_eq_zero.1 e4).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  calc X = signMatrix ε * (signMatrix ε * X) := by rw [← Matrix.mul_assoc, hI.mul_self, Matrix.one_mul]
    _ = 0 := by rw [e5, Matrix.mul_zero]

theorem coe_mul_expU (u : USign ε) (Y : unitaryLie (signMatrix ε)) (t : ℝ) :
    ((u * expU (t • Y) : USign ε) : Matrix n n ℂ) = (u : Matrix n n ℂ) * expCurve Y.1 t := by
  simp only [Subgroup.coe_mul, Units.val_mul, val_expU_coe, Submodule.coe_smul]
  rfl

/-- **`HasRD` from the right derivatives of a function of class `C¹` on a closed monoid.** -/
theorem hasRD_of_isC1 {S : Set (Matrix n n ℂ)} (hS : IsClosedMonoid S)
    (hSU : ∀ u : USign ε, (u : Matrix n n ℂ) ∈ S) (hlie : ∀ Y : unitaryLie (signMatrix ε), Y.1 ∈ lieSet S)
    {ψ : Matrix n n ℂ → ℂ} (hψ : IsC1 S ψ) (A B : n → n → Matrix n n ℂ)
    (hA : ∀ a b, A a b ∈ unitaryLie (signMatrix ε)) (hB : ∀ a b, B a b ∈ unitaryLie (signMatrix ε))
    (hE : ∀ a b, Matrix.single a b (1 : ℂ) = A a b + Complex.I • B a b) (dA dB : n → n → Matrix n n ℂ → ℂ)
    (hdA : ∀ a b, HasRDeriv S ψ (A a b) (dA a b)) (hdB : ∀ a b, HasRDeriv S ψ (B a b) (dB a b)) :
    HasRD (fun u : USign ε => ψ u) (fun a b u => dA a b u + Complex.I * dB a b u) := by
  have hAl : ∀ a b, A a b ∈ lieSet S := fun a b => hlie ⟨A a b, hA a b⟩
  have hBl : ∀ a b, B a b ∈ lieSet S := fun a b => hlie ⟨B a b, hB a b⟩
  refine ⟨fun a b => ?_, fun Y u => ?_⟩
  · have h1 := ((hdA a b).continuousOn hψ (hAl a b)).comp_continuous U.continuous_mat hSU
    have h2 := ((hdB a b).continuousOn hψ (hBl a b)).comp_continuous U.continuous_mat hSU
    exact h1.add (continuous_const.mul h2)
  -- the directions and their derivatives
  let bdir : (n × n) ⊕ (n × n) → Matrix n n ℂ := Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  let ddir : (n × n) ⊕ (n × n) → Matrix n n ℂ → ℂ := Sum.elim (fun p => dA p.1 p.2) (fun p => dB p.1 p.2)
  have hb : ∀ j, bdir j ∈ lieSet S := fun j => by
    rcases j with ⟨a, b⟩ | ⟨a, b⟩
    exacts [hAl a b, hBl a b]
  have hd : ∀ j, HasRDeriv S ψ (bdir j) (ddir j) := fun j => by
    rcases j with ⟨a, b⟩ | ⟨a, b⟩
    exacts [hdA a b, hdB a b]
  let c1 : (n × n) ⊕ (n × n) → ℝ := Sum.elim (fun p => (Y.1 p.1 p.2).re) (fun p => -(Y.1 p.1 p.2).im)
  let c2 : (n × n) ⊕ (n × n) → ℝ := Sum.elim (fun p => (Y.1 p.1 p.2).im) (fun p => (Y.1 p.1 p.2).re)
  have hmem : ∀ c : (n × n) ⊕ (n × n) → ℝ, ∑ j, c j • bdir j ∈ unitaryLie (signMatrix ε) := fun c =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (by
      rcases j with ⟨a, b⟩ | ⟨a, b⟩
      exacts [hA a b, hB a b])
  -- `Y = Σ c1 b + i Σ c2 b`
  have key : ∀ (y : ℂ) (P Q : Matrix n n ℂ), y.re • P + (-y.im) • Q + Complex.I • (y.im • P + y.re • Q) =
      y • (P + Complex.I • Q) := by
    intro y P Q
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    conv_rhs => rw [← Complex.re_add_im y]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsum : ∑ j, c1 j • bdir j + Complex.I • ∑ j, c2 j • bdir j = Y.1 := by
    calc ∑ j, c1 j • bdir j + Complex.I • ∑ j, c2 j • bdir j
        = ∑ a, ∑ b, Y.1 a b • (A a b + Complex.I • B a b) := by
          simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, c1, c2, bdir, Sum.elim_inl, Sum.elim_inr,
            Finset.smul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key _ _ _
      _ = ∑ a, ∑ b, Y.1 a b • Matrix.single a b (1 : ℂ) := by simp only [hE]
      _ = Y.1 := by
          conv_rhs => rw [Matrix.matrix_eq_sum_single Y.1]
          simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have h2 : ∑ j, c2 j • bdir j = 0 := by
    refine eq_zero_of_mem_unitaryLie (hmem c2) ?_
    have : Complex.I • ∑ j, c2 j • bdir j = Y.1 - ∑ j, c1 j • bdir j := by rw [← hsum]; abel
    rw [this]
    exact Submodule.sub_mem _ Y.2 (hmem c1)
  have h1 : ∑ j, c1 j • bdir j = Y.1 := by rw [← hsum, h2, smul_zero, add_zero]
  -- the two derivatives
  have hD1 := (hψ.sum_dir hS Finset.univ hb hd c1).2
  rw [h1] at hD1
  have hD2 := (hψ.sum_dir hS Finset.univ hb hd c2).2
  rw [h2] at hD2
  have hz : ∑ j, c2 j • ddir j u = 0 := (hD2.eq_on (HasRDeriv.zero_dir ψ) (hSU u)).trans rfl
  have keyc : ∀ y d1 d2 : ℂ, y * (d1 + Complex.I * d2) =
      (y.re • d1 + (-y.im) • d2) + Complex.I * (y.im • d1 + y.re • d2) := by
    intro y d1 d2
    simp only [Complex.real_smul, Complex.ofReal_neg]
    conv_lhs => rw [← Complex.re_add_im y]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hval : ∑ a, ∑ b, Y.1 a b * (dA a b u + Complex.I * dB a b u) =
      ∑ j, c1 j • ddir j u + Complex.I * ∑ j, c2 j • ddir j u := by
    calc ∑ a, ∑ b, Y.1 a b * (dA a b u + Complex.I * dB a b u)
        = ∑ a, ∑ b, (((Y.1 a b).re • dA a b u + (-(Y.1 a b).im) • dB a b u) +
            Complex.I * ((Y.1 a b).im • dA a b u + (Y.1 a b).re • dB a b u)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => keyc _ _ _
      _ = ∑ j, c1 j • ddir j u + Complex.I * ∑ j, c2 j • ddir j u := by
          simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, c1, c2, ddir, Sum.elim_inl, Sum.elim_inr,
            Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  rw [hval, hz, mul_zero, add_zero]
  refine (hD1 u (hSU u)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [coe_mul_expU]

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
