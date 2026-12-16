import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Glue
import TheoryLayer.Proofs.DiscreteSeries.Model
import TheoryLayer.Proofs.DiscreteSeries.Smooth
import TheoryLayer.Proofs.DiscreteSeries.L2
import TheoryLayer.Proofs.DiscreteSeries.BookParam

/-!
# The function `f`: smooth, square integrable, covariant, non-zero

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. For representations `A`, `B` of
`U(p)`, `U(q)`, `τ(k) = A(k_p) ⊗ B(k_q)` on `K` (`tau`), a parameter `l` and a vector `w`, the book's function is
`fB = ofF (fvec l τ w)`: the restriction to `U(p,q)` of `M ↦ ∫_K conj(ψ(M k)) τ(k) w dk`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Construction

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ maxCompact IsUpperBlock IsLowerBlock kron)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix repMatrix repMatrix_val repMatrix_toU toU
  toMatrix_toU IsContRep unitarySet isContRep_repMatrix)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat fvec goodSet)
open Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)

/-! ## The representation `τ = A ⊗ B` of `K` -/

section Rep

variable {JA : Type} [TheoryLayer.Sets.Finite JA] (A : Un N p → JA → JA → N.C)

/-- `k ↦ A(k_p)`, for `k` in the compact edition's `K`. -/
def rA (k : maxCompactU (sgn p q)) : Matrix JA JA ℂ := repMatrix A (blk₁ (emb hp hq) (kmat k))

/-- `k ↦ B(k_q)`. -/
def rB {JB : Type} [TheoryLayer.Sets.Finite JB] (B : Un N q → JB → JB → N.C) (k : maxCompactU (sgn p q)) :
    Matrix JB JB ℂ := repMatrix B (blk₂ (emb hp hq) (kmat k))

theorem continuous_rA (hA : IsRepresentationOfUn A) : Continuous (rA hp hq A) :=
  (isContRep_repMatrix A hA).continuousOn.comp_continuous (by unfold blk₁; fun_prop)
    (fun k => blk₁_mem_unitarySet hp hq k)

theorem rA_mul (hA : IsRepresentationOfUn A) (k k' : maxCompactU (sgn p q)) :
    rA hp hq A (k * k') = rA hp hq A k * rA hp hq A k' := by
  unfold rA
  rw [show kmat (k * k') = kmat k * kmat k' from rfl,
    (blk_mul (emb hp hq) (kmat_isBlockDiag hp hq k) (kmat_isBlockDiag hp hq k')).1]
  exact (isContRep_repMatrix A hA).map_mul _ (blk₁_mem_unitarySet hp hq k) _ (blk₁_mem_unitarySet hp hq k')

theorem rA_one (hA : IsRepresentationOfUn A) : rA hp hq A 1 = 1 := by
  unfold rA
  rw [show kmat (1 : maxCompactU (sgn p q)) = 1 from rfl, (blk_one (emb hp hq)).1]
  exact (isContRep_repMatrix A hA).map_one

variable {JB : Type} [TheoryLayer.Sets.Finite JB] (B : Un N q → JB → JB → N.C)

theorem continuous_rB (hB : IsRepresentationOfUn B) : Continuous (rB hp hq B) :=
  (isContRep_repMatrix B hB).continuousOn.comp_continuous (by unfold blk₂; fun_prop)
    (fun k => blk₂_mem_unitarySet hp hq k)

theorem rB_mul (hB : IsRepresentationOfUn B) (k k' : maxCompactU (sgn p q)) :
    rB hp hq B (k * k') = rB hp hq B k * rB hp hq B k' := by
  unfold rB
  rw [show kmat (k * k') = kmat k * kmat k' from rfl,
    (blk_mul (emb hp hq) (kmat_isBlockDiag hp hq k) (kmat_isBlockDiag hp hq k')).2]
  exact (isContRep_repMatrix B hB).map_mul _ (blk₂_mem_unitarySet hp hq k) _ (blk₂_mem_unitarySet hp hq k')

theorem rB_one (hB : IsRepresentationOfUn B) : rB hp hq B 1 = 1 := by
  unfold rB
  rw [show kmat (1 : maxCompactU (sgn p q)) = 1 from rfl, (blk_one (emb hp hq)).2]
  exact (isContRep_repMatrix B hB).map_one

/-- **`τ(k) = A(k_p) ⊗ B(k_q)`.** -/
def tau (k : maxCompactU (sgn p q)) : Matrix (Pair JA JB) (Pair JA JB) ℂ := kronC (rA hp hq A k) (rB hp hq B k)

theorem continuous_tau (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) :
    Continuous (tau hp hq A B) := by
  have h1 := continuous_rA hp hq A hA
  have h2 := continuous_rB hp hq B hB
  unfold tau kronC
  refine continuous_pi fun x => continuous_pi fun y => ?_
  exact ((continuous_apply y.fst).comp ((continuous_apply x.fst).comp h1)).mul
    ((continuous_apply y.snd).comp ((continuous_apply x.snd).comp h2))

theorem tau_mul (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (k k' : maxCompactU (sgn p q)) :
    tau hp hq A B (k * k') = tau hp hq A B k * tau hp hq A B k' := by
  unfold tau
  rw [kronC_mul, rA_mul hp hq A hA, rB_mul hp hq B hB]

/-- **The book's `A(k_p)` is `rA`**, for the upper block `k_p` of `k`. -/
theorem toMatrix_upper (k : Elem (maxCompact N p q)) (kp : Un N p) (h : IsUpperBlock k.val kp.val) :
    toMatrix N (A kp) = rA hp hq A (toK k) := by
  unfold rA
  rw [← repMatrix_val]
  congr 1
  ext i i'
  rw [kmat_toK]
  show complexHom N (kp.val i i') = complexHom N (k.val (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl i')))
  rw [h i i' (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl i')) rfl rfl]

/-- **The book's `B(k_q)` is `rB`**, for the lower block `k_q` of `k`. -/
theorem toMatrix_lower (k : Elem (maxCompact N p q)) (kq : Un N q) (h : IsLowerBlock k.val kq.val) :
    toMatrix N (B kq) = rB hp hq B (toK k) := by
  unfold rB
  rw [← repMatrix_val]
  congr 1
  ext j j'
  rw [kmat_toK]
  show complexHom N (kq.val j j') = complexHom N (k.val (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr j')))
  rw [h j j' (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr j')) rfl rfl]

end Rep


/-! ## The function -/

section F

open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix isSquareIntegrable_of_integrable Grp mat continuous_mat
  haarG)
open TheoryLayer.Proofs.DiscreteSeries.Smooth (ofF complexHom_ofF isSmooth_ofF isContinuousFunction_ofF)

variable {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → JA → JA → N.C)
  (B : Un N q → JB → JB → N.C) (l : HCParam (sgn p q))

/-- **The book's function** `f(g) = ∫_K conj(ψ(g k)) τ(k) w dk`. -/
def fB (w : Pair JA JB → ℂ) : Elem (unitaryPQ N p q) → Pair JA JB → N.C := ofF (fvec l (tau hp hq A B) w)

theorem mem_goodSet_toMatrix (g : Elem (unitaryPQ N p q)) : toMatrix N g.val ∈ goodSet l :=
  Psi.mem_goodSet l (toUS g)

theorem isSmooth_fB (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (w : Pair JA JB → ℂ)
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q)) :
    TheoryLayer.FunctionsOnGroups.IsSmooth hG (fB hp hq A B l w) :=
  isSmooth_ofF hG hc (Psi.isOpen_goodSet l)
    ((Psi.contDiffOn_fvec (continuous_tau hp hq A B hA hB) w).of_le le_top) (mem_goodSet_toMatrix l)

theorem complexHom_apply {J J' : Type} [TheoryLayer.Sets.Finite J'] [Fintype J'] (M : J → J' → N.C)
    (v : J' → N.C) (x : J) :
    complexHom N (apply M v x) = ((Matrix.of fun a b => complexHom N (M a b)) *ᵥ fun y => complexHom N (v y)) x := by
  rw [apply_eq, RingHom.map_mulVec]
  rfl

/-- **Covariance**: `(A(k_p) ⊗ B(k_q)) f(g k) = f(g)`. -/
theorem isCovariant_fB (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (w : Pair JA JB → ℂ) :
    TheoryLayer.DiscreteSeries.IsCovariant A B (fB hp hq A B l w) := by
  intro g gk k kp kq hgk hkp hkq
  funext x
  apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
  rw [complexHom_apply, toMatrix_kron]
  simp only [fB, complexHom_ofF]
  have e1 : (Matrix.of fun a a' => complexHom N (A kp a a')) = rA hp hq A (toK k) := toMatrix_upper hp hq A k kp hkp
  have e2 : (Matrix.of fun b b' => complexHom N (B kq b b')) = rB hp hq B (toK k) := toMatrix_lower hp hq B k kq hkq
  rw [e1, e2, hgk, toMatrix_product, ← kmat_toK]
  have := Psi.fvec_covariant (continuous_tau hp hq A B hA hB) (tau_mul hp hq A B hA hB) w
    (mem_goodSet_toMatrix l g) (toK k)
  exact congrFun this x

include hp hq in
theorem nonempty_idx : Nonempty (Idx N p q) :=
  ⟨emb hp hq (Sum.inl ⟨1, show (1 : N.Z) ≤ 1 ∧ (1 : N.Z) ≤ p from ⟨le_rfl, one_le_of_pos p hp⟩⟩)⟩

/-- **Square integrability**, from the decay of `ψ` with exponent `4 n² + 1` (at most the gap). -/
theorem isSquareIntegrable_fB (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (w : Pair JA JB → ℂ)
    {h : ℝ} (hg : l.HasGap h) (hch : ((4 * Fintype.card (Idx N p q) ^ 2 + 1 : ℕ) : ℝ) ≤ h)
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q)) :
    TheoryLayer.FunctionsOnGroups.IsSquareIntegrable (fB hp hq A B l w) := by
  have := nonempty_idx hp hq
  have hτ := continuous_tau hp hq A B hA hB
  obtain ⟨C, hC⟩ := Psi.exists_norm_fvec_le hg hch hτ w
  have hcon : ContinuousOn (fvec l (tau hp hq A B) w) (goodSet l) :=
    (Psi.contDiffOn_fvec hτ w).continuousOn
  refine isSquareIntegrable_of_integrable hG hc _ (isContinuousFunction_ofF hG hc hcon (mem_goodSet_toMatrix l))
    (fun j => ?_)
  have e : (fun g : Grp hG hc => Complex.normSq (complexHom N (fB hp hq A B l w (g : Elem (unitaryPQ N p q)) j))) =
      fun g => Complex.normSq (fvec l (tau hp hq A B) w (mat hG hc g) j) := by
    funext g; exact congrArg Complex.normSq (complexHom_ofF _ (g : Elem _) j)
  rw [e]
  have hcont : Continuous fun g : Grp hG hc => Complex.normSq (fvec l (tau hp hq A B) w (mat hG hc g) j) :=
    Complex.continuous_normSq.comp ((continuous_apply j).comp
      (hcon.comp_continuous (continuous_mat hG hc) (fun g => mem_goodSet_toMatrix l (g : Elem _))))
  refine L2.integrable_of_le_decay hG hc hcont (c := 2 * (4 * Fintype.card (Idx N p q) ^ 2 + 1)) (by omega)
    (C ^ 2) (fun g => ?_)
  have hb := hC (toUS (g : Elem (unitaryPQ N p q))) j
  have hx : 0 ≤ (2 / ‖(L2.grpEquiv hG hc g).1.1‖) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, pow_mul,
    show (2 / ‖(L2.grpEquiv hG hc g).1.1‖) ^ 2 = (2 / ‖(L2.grpEquiv hG hc g).1.1‖) ^ 2 from rfl]
  have hb' : ‖fvec l (tau hp hq A B) w (mat hG hc g) j‖ ≤ C * (2 / ‖(L2.grpEquiv hG hc g).1.1‖) ^
      (4 * Fintype.card (Idx N p q) ^ 2 + 1) := hb
  calc ‖fvec l (tau hp hq A B) w (mat hG hc g) j‖ ^ 2
      ≤ (C * (2 / ‖(L2.grpEquiv hG hc g).1.1‖) ^ (4 * Fintype.card (Idx N p q) ^ 2 + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb' 2
    _ = C ^ 2 * ((2 / ‖(L2.grpEquiv hG hc g).1.1‖) ^ 2) ^ (4 * Fintype.card (Idx N p q) ^ 2 + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] in
theorem det_ne_zero_of_unitarySet {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}
    (hM : M ∈ unitarySet I) : M.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse hM

/-- **`f ≠ 0` for some `w`**: the Schur models of `A` and `B` give a coefficient of `τ` equal to `m_Λ`. -/
theorem exists_fB_ne_zero (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) {a : Weight N p}
    {b : Weight N q} (ha : IsDominant a) (hb : IsDominant b) (hAi : IsIrreducible N A) (hAw : HasHighestWeight A hA a)
    (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b) {h : ℝ} (hg : l.HasGap h)
    (hΛ : l.lowestKType = BookParam.muval hp hq a b) :
    ∃ w, fB hp hq A B l w ≠ fun _ => TheoryLayer.Representations.zero N := by
  obtain ⟨dA, _, _, SA, TA, TA', ℓA, uA, hTA, -, hintA, -, -, hcoefA, -, -, -⟩ :=
    Model.exists_model A hA hAi a ha hAw
  obtain ⟨dB, _, _, SB, TB, TB', ℓB, uB, hTB, -, hintB, -, -, hcoefB, -, -, -⟩ :=
    Model.exists_model B hB hBi b hb hBw
  letI : Fintype (Pair dA dB) := Fintype.ofEquiv _ (TheoryLayer.Proofs.Sets.pairEquiv dA dB).symm
  let S : maxCompactU (sgn p q) → Matrix (Pair dA dB) (Pair dA dB) ℂ := fun k =>
    kronC (SA (blk₁ (emb hp hq) (kmat k))) (SB (blk₂ (emb hp hq) (kmat k)))
  have hTT : kronC TA' TB' * kronC TA TB = 1 := by rw [kronC_mul, hTA, hTB, kronC_one]
  have hρS : ∀ k, tau hp hq A B k * kronC TA TB = kronC TA TB * S k := by
    intro k
    unfold tau rA rB
    rw [kronC_mul, kronC_mul, hintA _ (blk₁_mem_unitarySet hp hq k), hintB _ (blk₂_mem_unitarySet hp hq k)]
  have hcoef : ∀ k, tensV ℓA ℓB ⬝ᵥ (S k *ᵥ tensV uA uB) = weightMinors l.lowestKType (kmat k) := by
    intro k
    rw [dot_kronC, hcoefA _ (det_ne_zero_of_unitarySet (blk₁_mem_unitarySet hp hq k)),
      hcoefB _ (det_ne_zero_of_unitarySet (blk₂_mem_unitarySet hp hq k)), hΛ,
      TheoryLayer.Proofs.DiscreteSeries.Coefficient.weightMinors_block (emb hp hq) _ (kmat k)
        (kmat_isBlockDiag hp hq k) (Psi.det_kmat_ne_zero k)]
    simp only [BookParam.muval_inl, BookParam.muval_inr]
    rfl
  obtain ⟨w, hw⟩ := Psi.exists_fvec_one_ne_zero hg (continuous_tau hp hq A B hA hB) S (kronC TA TB)
    (kronC TA' TB') hTT hρS _ _ hcoef
  refine ⟨w, fun h0 => hw ?_⟩
  funext v
  have hid : TheoryLayer.DiscreteSeries.unitaryPQ N p q (identity (Idx N p q)) :=
    (TheoryLayer.Proofs.DiscreteSeries.unitaryPQIsRealForm N p q).1.one_mem
  have := congrFun (congrFun h0 ⟨identity (Idx N p q), hid⟩) v
  have e := complexHom_ofF (G := unitaryPQ N p q) (fvec l (tau hp hq A B) w) ⟨identity (Idx N p q), hid⟩ v
  simp only [fB] at this
  rw [this, TheoryLayer.Proofs.UnitaryGroup2.toMatrix_identity] at e
  rw [← e]
  exact map_zero _

end F

end TheoryLayer.Proofs.DiscreteSeries.Construction
