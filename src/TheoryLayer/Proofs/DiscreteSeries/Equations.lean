import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Construction
import TheoryLayer.Proofs.DiscreteSeries.Vanish
import TheoryLayer.Proofs.DiscreteSeries.KTypes
import TheoryLayer.Proofs.HighestWeight.Classification

/-!
# The first-order equations

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`.

* `complexHom_crd`: the complexified right derivative of `f = fB` at `Z` is
  `R_Z f(g) = ∫_K conj(dψ(g k)(g θ(Z) k)) τ(k) w dk`, where `Z = A + i B` with `A`, `B` in the Lie algebra and
  `θ(Z) = A − i B = −J Z* J`. For `Z = E_{j̄ i}`, `θ(Z) = E_{i j̄}`; for `Z = E_{i j̄}`, `θ(Z) = E_{j̄ i}`.
* The intertwiner `φ` of the book becomes `φ' P(k) = σ(k) φ'` with `σ(k) = C(k_p) ⊗ D(k_q)`; by uniqueness `C ⊗ D`
  is conjugate to the Schur model of the weight `ν = (a + e_i | b − e_j)` (resp. `(a − e_i | b + e_j)`), which is
  excluded by the `K`-type lemma of the compact edition when `x_i < y_j` (resp. `x_i > y_j`): `ν − Λ = −β` with `β` a
  positive noncompact root. So all coefficients of `σ` kill `ψ` (`KTypes.kills_entries`), and `φ' H = 0`
  (`Vanish.vanish_general`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Equations

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.LieAlgebra (lieAlgebra add smul imag)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ maxCompact)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm complexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix repMatrix repMatrix_val repMatrix_toU toU
  toMatrix_toU unitarySet toMatrix_add toMatrix_smul complexHom_imag)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Construction
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat fvec goodSet)
open TheoryLayer.Proofs.DiscreteSeries.Smooth (ofF complexHom_ofF)
open MeasureTheory ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → JA → JA → N.C)
  (B : Un N q → JB → JB → N.C) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B)
  (l : HCParam (sgn p q))

/-! ## The complexified right derivative of `f` -/

theorem theta_eq {Z A' B' : Matrix (Idx N p q) (Idx N p q) ℂ}
    (hA : star A' * signM N p q + signM N p q * A' = 0) (hB : star B' * signM N p q + signM N p q * B' = 0)
    (hZ : Z = A' + Complex.I • B') : A' - Complex.I • B' = theta (signM N p q) Z := by
  have hJJ := signM_mul_self N p q
  have hA' : theta (signM N p q) A' = A' := (lie_iff hJJ A').1 hA
  have hB' : theta (signM N p q) B' = B' := (lie_iff hJJ B').1 hB
  rw [hZ, theta_add, theta_smul, hA', hB', Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- **The complexified right derivative of `f`.** -/
theorem complexHom_crd (w : Pair JA JB → ℂ) (hG : IsMatrixGroup (unitaryPQ N p q))
    (hc : TheoryLayer.FunctionsOnGroups.IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (Z : Idx N p q → Idx N p q → N.C) (g : Elem (unitaryPQ N p q)) (v : Pair JA JB) :
    complexHom N (complexRightDerivative hG hc hR (fB hp hq A B l w) (isSmooth_fB hp hq A B l hA hB w hG hc) Z g v) =
      ∫ k, conj (fderiv ℂ l.dsCoeff (toMatrix N g.val * kmat k)
        ((toMatrix N g.val * theta (signM N p q) (toMatrix N Z)) * kmat k)) * (tau hp hq A B k *ᵥ w) v
        ∂haarK (sgn p q) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hZ⟩ := hR.1 Z
  have hτ := continuous_tau hp hq A B hA hB
  have hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fvec l (tau hp hq A B) w) (goodSet l) :=
    (Psi.contDiffOn_fvec (l := l) hτ w).of_le le_top
  have h1 := Smooth.complexRightDerivative_ofF hG hc hR (Psi.isOpen_goodSet l) hF (mem_goodSet_toMatrix l)
    (isSmooth_fB hp hq A B l hA hB w hG hc) Z A₀ B₀ hA₀ hB₀ hZ
  have h2 := congrFun (congrFun h1 g) v
  erw [h2]
  rw [complexHom_ofF, Psi.fderiv_fvec_complex hτ w (mem_goodSet_toMatrix l g)]
  have hZ' : toMatrix N Z = toMatrix N A₀ + Complex.I • toMatrix N B₀ := by
    rw [hZ, toMatrix_add, toMatrix_smul, complexHom_imag]
  have key := theta_eq ((lieAlgebra_unitaryPQ_iff A₀).1 hA₀) ((lieAlgebra_unitaryPQ_iff B₀).1 hB₀) hZ'
  rw [← key, mul_sub, mul_smul_comm]


/-- `θ(E_{rs}) = E_{sr}` when `r`, `s` lie in different blocks. -/
theorem theta_single (r s : Idx N p q) (h : ((sgn p q r : ℤ) : ℂ) * ((sgn p q s : ℤ) : ℂ) = -1) :
    theta (signM N p q) (Matrix.single r s 1) = Matrix.single s r 1 := by
  rw [← signMatrix_sgn]
  ext x y
  simp only [theta, _root_.signMatrix, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.star_apply, Matrix.single_apply]
  by_cases hx : s = x <;> by_cases hy : r = y
  · subst hx hy; simp; linear_combination -h
  · simp [hx, hy]
  · simp [hx]
  · simp [hx]

omit [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] in
theorem toMatrix_elementary' (r s : Idx N p q) : toMatrix N (elementary r s) = Matrix.single r s 1 :=
  TheoryLayer.Proofs.HighestWeight.toMatrix_elementary r s

theorem theta_Ep (i : Index N p) (j : Index N q) :
    theta (signM N p q) (toMatrix N (elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inl i)))) =
      Vanish.Ep (emb hp hq) i j := by
  rw [toMatrix_elementary', theta_single _ _ (by rw [sgn_inr, sgn_inl]; norm_num)]
  rfl

theorem theta_Em (i : Index N p) (j : Index N q) :
    theta (signM N p q) (toMatrix N (elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inr j)))) =
      Vanish.Em (emb hp hq) i j := by
  rw [toMatrix_elementary', theta_single _ _ (by rw [sgn_inr, sgn_inl]; norm_num)]
  rfl

/-! ## The excluded weights -/

section Nu

open TheoryLayer.DiscreteSeries (raise lower rowX rowY)

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] in
/-- **Outside the cone**: `e_r − e_{r'}` with `l_r < l_{r'}`. -/
theorem not_mem_rootCone {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (l : HCParam ε) {r r' : n}
    (h : l r < l r') : (fun x => (if x = r then 1 else 0) - (if x = r' then 1 else 0)) ∉ l.rootCone := by
  intro hmem
  have := hmem (-l) (fun i j h => by simp only [Pi.neg_apply]; omega)
  have hne : r ≠ r' := fun e => by rw [e] at h; exact lt_irrefl _ h
  simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Pi.neg_apply] at this
  omega

variable (a : Weight N p) (b : Weight N q)

/-- `ν = (a + e_i | b − e_j)`. -/
def nuP (i : Index N p) (j : Index N q) (r : Idx N p q) : ℤ :=
  BookParam.muval hp hq a b r + (if r = emb hp hq (Sum.inl i) then 1 else 0) -
    (if r = emb hp hq (Sum.inr j) then 1 else 0)

/-- `ν = (a − e_i | b + e_j)`. -/
def nuM (i : Index N p) (j : Index N q) (r : Idx N p q) : ℤ :=
  BookParam.muval hp hq a b r - (if r = emb hp hq (Sum.inl i) then 1 else 0) +
    (if r = emb hp hq (Sum.inr j) then 1 else 0)

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem intEquiv_raise {n : N.Z} (a : Weight N n) (i i' : Index N n) :
    intEquiv N.Z (raise a i i') = intEquiv N.Z (a i') + (if i' = i then 1 else 0) := by
  unfold raise
  split_ifs
  · show intEquiv N.Z (a i' + 1) = _
    simp [map_add]
  · simp

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem intEquiv_lower {n : N.Z} (a : Weight N n) (i i' : Index N n) :
    intEquiv N.Z (lower a i i') = intEquiv N.Z (a i') - (if i' = i then 1 else 0) := by
  unfold lower
  split_ifs
  · show intEquiv N.Z (a i' - 1) = _
    simp [map_sub]
  · simp

theorem nuP_inl (i i' : Index N p) (j : Index N q) :
    nuP hp hq a b i j (emb hp hq (Sum.inl i')) = intEquiv N.Z (raise a i i') := by
  simp [nuP, intEquiv_raise, BookParam.muval_inl, EmbeddingLike.apply_eq_iff_eq]

theorem nuP_inr (i : Index N p) (j j' : Index N q) :
    nuP hp hq a b i j (emb hp hq (Sum.inr j')) = intEquiv N.Z (lower b j j') := by
  simp [nuP, intEquiv_lower, BookParam.muval_inr, EmbeddingLike.apply_eq_iff_eq]

theorem nuM_inl (i i' : Index N p) (j : Index N q) :
    nuM hp hq a b i j (emb hp hq (Sum.inl i')) = intEquiv N.Z (lower a i i') := by
  simp [nuM, intEquiv_lower, BookParam.muval_inl, EmbeddingLike.apply_eq_iff_eq]

theorem nuM_inr (i : Index N p) (j j' : Index N q) :
    nuM hp hq a b i j (emb hp hq (Sum.inr j')) = intEquiv N.Z (raise b j j') := by
  simp [nuM, intEquiv_raise, BookParam.muval_inr, EmbeddingLike.apply_eq_iff_eq]

theorem hs_of (ha : IsDominant a) (hb : IsDominant b)
    (hgap : TheoryLayer.DiscreteSeries.HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b) :
    ∀ r r' : Idx N p q, r ≠ r' → 2 ≤ |BookParam.sval hp hq a b r - BookParam.sval hp hq a b r'| := by
  have hp' : (0 : N.Z) < p := hp
  have hq' : (0 : N.Z) < q := hq
  have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp'; rwa [map_zero] at this
  have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq'; rwa [map_zero] at this
  have hg : 2 ≤ intEquiv N.Z (TheoryLayer.DiscreteSeries.largeGap N p q) := by
    rw [BookParam.largeGap_eq]; nlinarith
  exact BookParam.two_le_abs_sval hp hq a b ha hb hgap hg

/-- **`m_ν` kills `ψ` for `ν = (a + e_i | b − e_j)`, `x_i < y_j`.** -/
theorem kills_nuP (ha : IsDominant a) (hb : IsDominant b)
    (hgap : TheoryLayer.DiscreteSeries.HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b)
    (i : Index N p) (j : Index N q) (hxy : rowX a i < rowY b j) (hraise : IsDominant (raise a i))
    (hlower : IsDominant (lower b j)) :
    Psi.Kills (ε := sgn p q) (Param.param (BookParam.sval hp hq a b))
      (fun k => weightMinors (nuP hp hq a b i j) (kmat k)) := by
  set l : HCParam (sgn p q) := Param.param (BookParam.sval hp hq a b)
  have hs := hs_of hp hq a b ha hb hgap
  have hgl := BookParam.hasGap_sval hp hq a b ha hb hgap
  have hΛ := BookParam.lowestKType_sval hp hq a b ha hb hgap
  have hne_emb : emb hp hq (Sum.inl i) ≠ emb hp hq (Sum.inr j) := fun h => by
    have := (emb hp hq).injective h; simp at this
  refine Psi.kills_weightMinors l hgl ?_ ?_ ?_
  · intro r r' hε hlt
    obtain ⟨x, rfl⟩ := (emb hp hq).surjective r
    obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
    have hlt' : l (emb hp hq x') < l (emb hp hq x) := by simp only [Pi.neg_apply] at hlt; omega
    rw [Param.param_lt_iff hs] at hlt'
    rcases x with i₁ | j₁ <;> rcases x' with i₂ | j₂
    · rw [BookParam.sval_inl, BookParam.sval_inl, BookParam.lt_rowX_iff a ha] at hlt'
      rw [nuP_inl, nuP_inl]
      exact (map_le_map_iff (intEquiv N.Z)).2 (hraise i₁ i₂ hlt')
    · exact absurd hε (by rw [sgn_inl, sgn_inr]; decide)
    · exact absurd hε (by rw [sgn_inl, sgn_inr]; decide)
    · rw [BookParam.sval_inr, BookParam.sval_inr, BookParam.lt_rowY_iff b hb] at hlt'
      rw [nuP_inr, nuP_inr]
      exact (map_le_map_iff (intEquiv N.Z)).2 (hlower j₁ j₂ hlt')
  · rw [hΛ]
    intro h
    have := congrFun h (emb hp hq (Sum.inl i))
    simp [nuP, hne_emb] at this
  · rw [hΛ]
    have e : nuP hp hq a b i j - BookParam.muval hp hq a b = fun x =>
        (if x = emb hp hq (Sum.inl i) then 1 else 0) - (if x = emb hp hq (Sum.inr j) then 1 else 0) := by
      funext x; simp only [nuP, Pi.sub_apply]; ring
    rw [e]
    refine not_mem_rootCone l ((Param.param_lt_iff hs).2 ?_)
    rw [BookParam.sval_inl, BookParam.sval_inr]
    exact (map_lt_map_iff (intEquiv N.Z)).2 hxy

/-- **`m_ν` kills `ψ` for `ν = (a − e_i | b + e_j)`, `x_i > y_j`.** -/
theorem kills_nuM (ha : IsDominant a) (hb : IsDominant b)
    (hgap : TheoryLayer.DiscreteSeries.HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b)
    (i : Index N p) (j : Index N q) (hyx : rowY b j < rowX a i) (hlower : IsDominant (lower a i))
    (hraise : IsDominant (raise b j)) :
    Psi.Kills (ε := sgn p q) (Param.param (BookParam.sval hp hq a b))
      (fun k => weightMinors (nuM hp hq a b i j) (kmat k)) := by
  set l : HCParam (sgn p q) := Param.param (BookParam.sval hp hq a b)
  have hs := hs_of hp hq a b ha hb hgap
  have hgl := BookParam.hasGap_sval hp hq a b ha hb hgap
  have hΛ := BookParam.lowestKType_sval hp hq a b ha hb hgap
  have hne_emb : emb hp hq (Sum.inl i) ≠ emb hp hq (Sum.inr j) := fun h => by
    have := (emb hp hq).injective h; simp at this
  refine Psi.kills_weightMinors l hgl ?_ ?_ ?_
  · intro r r' hε hlt
    obtain ⟨x, rfl⟩ := (emb hp hq).surjective r
    obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
    have hlt' : l (emb hp hq x') < l (emb hp hq x) := by simp only [Pi.neg_apply] at hlt; omega
    rw [Param.param_lt_iff hs] at hlt'
    rcases x with i₁ | j₁ <;> rcases x' with i₂ | j₂
    · rw [BookParam.sval_inl, BookParam.sval_inl, BookParam.lt_rowX_iff a ha] at hlt'
      rw [nuM_inl, nuM_inl]
      exact (map_le_map_iff (intEquiv N.Z)).2 (hlower i₁ i₂ hlt')
    · exact absurd hε (by rw [sgn_inl, sgn_inr]; decide)
    · exact absurd hε (by rw [sgn_inl, sgn_inr]; decide)
    · rw [BookParam.sval_inr, BookParam.sval_inr, BookParam.lt_rowY_iff b hb] at hlt'
      rw [nuM_inr, nuM_inr]
      exact (map_le_map_iff (intEquiv N.Z)).2 (hraise j₁ j₂ hlt')
  · rw [hΛ]
    intro h
    have := congrFun h (emb hp hq (Sum.inl i))
    simp [nuM, hne_emb] at this
  · rw [hΛ]
    have e : nuM hp hq a b i j - BookParam.muval hp hq a b = fun x =>
        (if x = emb hp hq (Sum.inr j) then 1 else 0) - (if x = emb hp hq (Sum.inl i) then 1 else 0) := by
      funext x; simp only [nuM, Pi.sub_apply]; ring
    rw [e]
    refine not_mem_rootCone l ((Param.param_lt_iff hs).2 ?_)
    rw [BookParam.sval_inl, BookParam.sval_inr]
    exact (map_lt_map_iff (intEquiv N.Z)).2 hyx

end Nu


/-! ## The coefficients of `C ⊗ D` -/

section Sigma

/-- `σ(k) = C(k_p) ⊗ D(k_q)`. -/
def sigmaK {JC JD : Type} [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD] (C : Un N p → JC → JC → N.C)
    (D : Un N q → JD → JD → N.C) (k : maxCompactU (sgn p q)) : Matrix (Pair JC JD) (Pair JC JD) ℂ :=
  kronC (repMatrix C (blk₁ (emb hp hq) (kmat k))) (repMatrix D (blk₂ (emb hp hq) (kmat k)))

/-- **All coefficients of `C ⊗ D` kill `ψ`**, if `m_ν` does, for the highest weight `ν` of `C ⊗ D`. -/
theorem kills_sigma {JC JD : Type} [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD]
    (C : Un N p → JC → JC → N.C) (D : Un N q → JD → JD → N.C) (hC : IsRepresentationOfUn C)
    (hD : IsRepresentationOfUn D) (hCi : IsIrreducible N C) (hDi : IsIrreducible N D) {wC : Weight N p}
    {wD : Weight N q} (hwC : IsDominant wC) (hwD : IsDominant wD) (hCw : HasHighestWeight C hC wC)
    (hDw : HasHighestWeight D hD wD) (ν : Idx N p q → ℤ)
    (hν₁ : ∀ i', ν (emb hp hq (Sum.inl i')) = intEquiv N.Z (wC i'))
    (hν₂ : ∀ j', ν (emb hp hq (Sum.inr j')) = intEquiv N.Z (wD j'))
    (hkill : Psi.Kills l (fun k => weightMinors ν (kmat k))) (x y : Pair JC JD) :
    Psi.Kills l (fun k => sigmaK hp hq C D k x y) := by
  obtain ⟨dC, _, _, SC, TC, TC', ℓC, uC, -, hTC2, hintC, hmulC, honeC, hcoefC, hℓC, huC, hirrC⟩ :=
    Model.exists_model C hC hCi wC hwC hCw
  obtain ⟨dD, _, _, SD, TD, TD', ℓD, uD, -, hTD2, hintD, hmulD, honeD, hcoefD, hℓD, huD, hirrD⟩ :=
    Model.exists_model D hD hDi wD hwD hDw
  letI : Fintype (Pair dC dD) := Fintype.ofEquiv _ (TheoryLayer.Proofs.Sets.pairEquiv dC dD).symm
  have hblk := kmat_isBlockDiag hp hq
  have hent := KTypes.kills_entries (emb hp hq) (sgn_inl hp hq) (sgn_inr hp hq) hblk l SC SD hmulC honeC
    hmulD honeD hirrC hirrD hℓC huC hℓD huD ν (fun k => by
      rw [hcoefC _ (det_ne_zero_of_unitarySet (blk₁_mem_unitarySet hp hq k)),
        hcoefD _ (det_ne_zero_of_unitarySet (blk₂_mem_unitarySet hp hq k)),
        Coefficient.weightMinors_block (emb hp hq) ν (kmat k) (hblk k) (Psi.det_kmat_ne_zero k)]
      simp only [hν₁, hν₂]
      rfl) hkill
  have hrepC : ∀ k : maxCompactU (sgn p q), repMatrix C (blk₁ (emb hp hq) (kmat k)) =
      TC * SC (blk₁ (emb hp hq) (kmat k)) * TC' := fun k => by
    rw [← hintC _ (blk₁_mem_unitarySet hp hq k), Matrix.mul_assoc, hTC2, Matrix.mul_one]
  have hrepD : ∀ k : maxCompactU (sgn p q), repMatrix D (blk₂ (emb hp hq) (kmat k)) =
      TD * SD (blk₂ (emb hp hq) (kmat k)) * TD' := fun k => by
    rw [← hintD _ (blk₂_mem_unitarySet hp hq k), Matrix.mul_assoc, hTD2, Matrix.mul_one]
  have hσ : ∀ k, sigmaK hp hq C D k = kronC TC TD *
      kronC (SC (blk₁ (emb hp hq) (kmat k))) (SD (blk₂ (emb hp hq) (kmat k))) * kronC TC' TD' := fun k => by
    rw [sigmaK, hrepC, hrepD, kronC_mul, kronC_mul]
  have e : (fun k => sigmaK hp hq C D k x y) = ∑ u : Pair dC dD, ∑ v : Pair dC dD,
      (kronC TC TD x u * kronC TC' TD' v y) • fun k =>
        SC (blk₁ (emb hp hq) (kmat k)) u.fst v.fst * SD (blk₂ (emb hp hq) (kmat k)) u.snd v.snd := by
    funext k
    rw [hσ k]
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [kronC]
    ring
  show _ ∈ Psi.killsSubmodule l
  rw [e]
  exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
    Submodule.smul_mem _ _ (hent u.fst v.fst u.snd v.snd)

end Sigma


/-! ## The intertwiners -/

section Transport

open TheoryLayer.DiscreteSeries (plusAction minusAction kron conjMatrix)

/-- `k_p` as an element of the book's `U(p)`. -/
def kpOf (k : maxCompactU (sgn p q)) : Un N p := toU N (blk₁_mem_unitarySet hp hq k)

/-- `k_q` as an element of the book's `U(q)`. -/
def kqOf (k : maxCompactU (sgn p q)) : Un N q := toU N (blk₂_mem_unitarySet hp hq k)

theorem map_plusAction (k : maxCompactU (sgn p q)) :
    (Matrix.of (plusAction A B (kpOf hp hq k) (kqOf hp hq k))).map (complexHom N) =
      Vanish.plusM (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k) := by
  ext x y
  simp only [Matrix.map_apply, Matrix.of_apply, plusAction, kron, conjMatrix, Vanish.plusM, kronC,
    TheoryLayer.Proofs.Fields.mul_def, map_mul,
    TheoryLayer.Proofs.UnitaryGroup2.complexHom_conj]
  have e1 : ∀ a a', complexHom N (A (kpOf hp hq k) a a') = rA hp hq A k a a' := fun a a' => by
    rw [rA, repMatrix_toU A (blk₁_mem_unitarySet hp hq k)]; rfl
  have e2 : ∀ b b', complexHom N (B (kqOf hp hq k) b b') = rB hp hq B k b b' := fun b b' => by
    rw [rB, repMatrix_toU B (blk₂_mem_unitarySet hp hq k)]; rfl
  have e3 : ∀ i i', complexHom N ((kpOf hp hq k).val i i') = blk₁ (emb hp hq) (kmat k) i i' := fun i i' =>
    congrFun (congrFun (toMatrix_toU (N := N) (blk₁_mem_unitarySet hp hq k)) i) i'
  have e4 : ∀ j j', complexHom N ((kqOf hp hq k).val j j') = blk₂ (emb hp hq) (kmat k) j j' := fun j j' =>
    congrFun (congrFun (toMatrix_toU (N := N) (blk₂_mem_unitarySet hp hq k)) j) j'
  rw [e1, e2, e3, e4]
  rfl

theorem map_minusAction (k : maxCompactU (sgn p q)) :
    (Matrix.of (minusAction A B (kpOf hp hq k) (kqOf hp hq k))).map (complexHom N) =
      Vanish.minusM (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k) := by
  ext x y
  simp only [Matrix.map_apply, Matrix.of_apply, minusAction, kron, conjMatrix, Vanish.minusM, kronC,
    TheoryLayer.Proofs.Fields.mul_def, map_mul,
    TheoryLayer.Proofs.UnitaryGroup2.complexHom_conj]
  have e1 : ∀ a a', complexHom N (A (kpOf hp hq k) a a') = rA hp hq A k a a' := fun a a' => by
    rw [rA, repMatrix_toU A (blk₁_mem_unitarySet hp hq k)]; rfl
  have e2 : ∀ b b', complexHom N (B (kqOf hp hq k) b b') = rB hp hq B k b b' := fun b b' => by
    rw [rB, repMatrix_toU B (blk₂_mem_unitarySet hp hq k)]; rfl
  have e3 : ∀ i i', complexHom N ((kpOf hp hq k).val i i') = blk₁ (emb hp hq) (kmat k) i i' := fun i i' =>
    congrFun (congrFun (toMatrix_toU (N := N) (blk₁_mem_unitarySet hp hq k)) i) i'
  have e4 : ∀ j j', complexHom N ((kqOf hp hq k).val j j') = blk₂ (emb hp hq) (kmat k) j j' := fun j j' =>
    congrFun (congrFun (toMatrix_toU (N := N) (blk₂_mem_unitarySet hp hq k)) j) j'
  rw [e1, e2, e3, e4]
  rfl

theorem map_kron_CD {JC JD : Type} [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD]
    (C : Un N p → JC → JC → N.C) (D : Un N q → JD → JD → N.C) (k : maxCompactU (sgn p q)) :
    (Matrix.of (kron (C (kpOf hp hq k)) (D (kqOf hp hq k)))).map (complexHom N) = sigmaK hp hq C D k := by
  ext x y
  simp only [Matrix.map_apply, Matrix.of_apply, kron, sigmaK, kronC, TheoryLayer.Proofs.Fields.mul_def, map_mul]
  rw [repMatrix_toU C (blk₁_mem_unitarySet hp hq k), repMatrix_toU D (blk₂_mem_unitarySet hp hq k)]
  rfl

/-- **The intertwiner, in Mathlib's terms.** -/
theorem map_intertwiner {V W : Type} [TheoryLayer.Sets.Finite V] [TheoryLayer.Sets.Finite W]
    (φ : W → V → N.C) (P : V → V → N.C) (S : W → W → N.C) (h : product φ P = product S φ) :
    (Matrix.of φ).map (complexHom N) * (Matrix.of P).map (complexHom N) =
      (Matrix.of S).map (complexHom N) * (Matrix.of φ).map (complexHom N) := by
  rw [product_eq, product_eq] at h
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]

end Transport


/-! ## The equations -/

section Main

open TheoryLayer.DiscreteSeries (raise lower rowX rowY plusAction minusAction kron IsHPlus IsHMinus)
open TheoryLayer.Proofs.HighestWeight (irreducibleHasHighestWeight)

variable (a : Weight N p) (b : Weight N q)

theorem kmat_mul_star (k : maxCompactU (sgn p q)) : kmat k * star (kmat k) = 1 :=
  mul_eq_one_comm.1 (kmat_unitary k)

/-- **The equation for `H₊`.** -/
theorem plus_part (ha : IsDominant a) (hb : IsDominant b)
    (hgap : TheoryLayer.DiscreteSeries.HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b)
    (w : Pair JA JB → ℂ) (hG : IsMatrixGroup (unitaryPQ N p q))
    (hc : TheoryLayer.FunctionsOnGroups.IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (g : Elem (unitaryPQ N p q)) (i : Index N p) (j : Index N q) (hxy : rowX a i < rowY b j)
    {JC JD : Type} [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD] (C : Un N p → JC → JC → N.C)
    (D : Un N q → JD → JD → N.C) (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D)
    (hCi : IsIrreducible N C) (hCw : HasHighestWeight C hC (raise a i)) (hDi : IsIrreducible N D)
    (hDw : HasHighestWeight D hD (lower b j))
    (φ : Pair JC JD → Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C)
    (hφ : ∀ kp kq, product φ (plusAction A B kp kq) = product (kron (C kp) (D kq)) φ) :
    ∃ H, IsHPlus hG hc hR (fB hp hq A B (Param.param (BookParam.sval hp hq a b)) w)
      (isSmooth_fB hp hq A B _ hA hB w hG hc) g H ∧ apply φ H = TheoryLayer.Representations.zero N := by
  set l : HCParam (sgn p q) := Param.param (BookParam.sval hp hq a b)
  have hwC := (irreducibleHasHighestWeight N p JC C hC hCi).2.2 _ hCw
  have hwD := (irreducibleHasHighestWeight N q JD D hD hDi).2.2 _ hDw
  have hσ := kills_sigma hp hq l C D hC hD hCi hDi hwC hwD hCw hDw (nuP hp hq a b i j)
    (fun i' => nuP_inl hp hq a b i i' j) (fun j' => nuP_inr hp hq a b i j j')
    (kills_nuP hp hq a b ha hb hgap i j hxy hwC hwD)
  refine ⟨fun x => complexRightDerivative hG hc hR (fB hp hq A B l w) (isSmooth_fB hp hq A B l hA hB w hG hc)
    (elementary (emb hp hq (Sum.inr x.snd.snd)) (emb hp hq (Sum.inl x.fst.snd))) g ⟨x.fst.fst, x.snd.fst⟩,
    ?_, ?_⟩
  · intro i' j' r s α β hr hs
    have e1 : r = emb hp hq (Sum.inr j') := Elem.ext' (by rw [hr]; rfl)
    have e2 : s = emb hp hq (Sum.inl i') := Elem.ext' (by rw [hs]; rfl)
    subst e1 e2
    rfl
  · set G0 := toMatrix N g.val
    have hG0 : G0 ∈ goodSet l := mem_goodSet_toMatrix l g
    let φ' : Matrix (Pair JC JD) (Pair (Pair JA (Index N p)) (Pair JB (Index N q))) ℂ :=
      (Matrix.of φ).map (complexHom N)
    let h : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → maxCompactU (sgn p q) → ℂ := fun x k =>
      conj (fderiv ℂ l.dsCoeff (G0 * kmat k) ((G0 * Vanish.Ep (emb hp hq) x.fst.snd x.snd.snd) * kmat k)) *
        (kronC (rA hp hq A k) (rB hp hq B k) *ᵥ w) ⟨x.fst.fst, x.snd.fst⟩
    have hcτ : Continuous fun k => kronC (rA hp hq A k) (rB hp hq B k) *ᵥ w :=
      (continuous_tau hp hq A B hA hB).matrix_mulVec continuous_const
    have hint : ∀ x, Integrable (h x) (haarK (sgn p q)) := fun x =>
      Psi.integrable_on_K ((Complex.continuous_conj.comp (Psi.continuous_fderiv_comp hG0 _)).mul
        ((continuous_apply (⟨x.fst.fst, x.snd.fst⟩ : Pair JA JB)).comp hcτ))
    have hφ' : ∀ k, φ' * Vanish.plusM (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k) = sigmaK hp hq C D k * φ' :=
      fun k => by
        rw [← map_plusAction, ← map_kron_CD]
        exact map_intertwiner _ _ _ (hφ _ _)
    have hvan := Vanish.vanish_general l (sigmaK hp hq C D) hσ
      (fun k => Vanish.plusM (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k)) φ' hφ' (toUS g)
      (fun x => Vanish.Ep (emb hp hq) x.fst.snd x.snd.snd) (fun x => w ⟨x.fst.fst, x.snd.fst⟩) h hint
      (fun k => Vanish.integrand_plus (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k) G0
        (kmat_isBlockDiag hp hq k) (kmat_mul_star k) _ w)
    funext x
    apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
    rw [complexHom_apply]
    have e : (fun y => complexHom N (complexRightDerivative hG hc hR (fB hp hq A B l w)
        (isSmooth_fB hp hq A B l hA hB w hG hc)
        (elementary (emb hp hq (Sum.inr y.snd.snd)) (emb hp hq (Sum.inl y.fst.snd))) g ⟨y.fst.fst, y.snd.fst⟩)) =
        fun y => ∫ k, h y k ∂haarK (sgn p q) := by
      funext y
      rw [complexHom_crd hp hq A B hA hB l, theta_Ep]
      rfl
    rw [e]
    exact (congrFun hvan x).trans (map_zero (complexHom N)).symm

/-- **The equation for `H₋`.** -/
theorem minus_part (ha : IsDominant a) (hb : IsDominant b)
    (hgap : TheoryLayer.DiscreteSeries.HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b)
    (w : Pair JA JB → ℂ) (hG : IsMatrixGroup (unitaryPQ N p q))
    (hc : TheoryLayer.FunctionsOnGroups.IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (g : Elem (unitaryPQ N p q)) (i : Index N p) (j : Index N q) (hyx : rowY b j < rowX a i)
    {JC JD : Type} [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD] (C : Un N p → JC → JC → N.C)
    (D : Un N q → JD → JD → N.C) (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D)
    (hCi : IsIrreducible N C) (hCw : HasHighestWeight C hC (lower a i)) (hDi : IsIrreducible N D)
    (hDw : HasHighestWeight D hD (raise b j))
    (φ : Pair JC JD → Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C)
    (hφ : ∀ kp kq, product φ (minusAction A B kp kq) = product (kron (C kp) (D kq)) φ) :
    ∃ H, IsHMinus hG hc hR (fB hp hq A B (Param.param (BookParam.sval hp hq a b)) w)
      (isSmooth_fB hp hq A B _ hA hB w hG hc) g H ∧ apply φ H = TheoryLayer.Representations.zero N := by
  set l : HCParam (sgn p q) := Param.param (BookParam.sval hp hq a b)
  have hwC := (irreducibleHasHighestWeight N p JC C hC hCi).2.2 _ hCw
  have hwD := (irreducibleHasHighestWeight N q JD D hD hDi).2.2 _ hDw
  have hσ := kills_sigma hp hq l C D hC hD hCi hDi hwC hwD hCw hDw (nuM hp hq a b i j)
    (fun i' => nuM_inl hp hq a b i i' j) (fun j' => nuM_inr hp hq a b i j j')
    (kills_nuM hp hq a b ha hb hgap i j hyx hwC hwD)
  refine ⟨fun x => complexRightDerivative hG hc hR (fB hp hq A B l w) (isSmooth_fB hp hq A B l hA hB w hG hc)
    (elementary (emb hp hq (Sum.inl x.fst.snd)) (emb hp hq (Sum.inr x.snd.snd))) g ⟨x.fst.fst, x.snd.fst⟩,
    ?_, ?_⟩
  · intro i' j' r s α β hr hs
    have e1 : r = emb hp hq (Sum.inl i') := Elem.ext' (by rw [hr]; rfl)
    have e2 : s = emb hp hq (Sum.inr j') := Elem.ext' (by rw [hs]; rfl)
    subst e1 e2
    rfl
  · set G0 := toMatrix N g.val
    have hG0 : G0 ∈ goodSet l := mem_goodSet_toMatrix l g
    let φ' : Matrix (Pair JC JD) (Pair (Pair JA (Index N p)) (Pair JB (Index N q))) ℂ :=
      (Matrix.of φ).map (complexHom N)
    let h : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → maxCompactU (sgn p q) → ℂ := fun x k =>
      conj (fderiv ℂ l.dsCoeff (G0 * kmat k) ((G0 * Vanish.Em (emb hp hq) x.fst.snd x.snd.snd) * kmat k)) *
        (kronC (rA hp hq A k) (rB hp hq B k) *ᵥ w) ⟨x.fst.fst, x.snd.fst⟩
    have hcτ : Continuous fun k => kronC (rA hp hq A k) (rB hp hq B k) *ᵥ w :=
      (continuous_tau hp hq A B hA hB).matrix_mulVec continuous_const
    have hint : ∀ x, Integrable (h x) (haarK (sgn p q)) := fun x =>
      Psi.integrable_on_K ((Complex.continuous_conj.comp (Psi.continuous_fderiv_comp hG0 _)).mul
        ((continuous_apply (⟨x.fst.fst, x.snd.fst⟩ : Pair JA JB)).comp hcτ))
    have hφ' : ∀ k, φ' * Vanish.minusM (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k) = sigmaK hp hq C D k * φ' :=
      fun k => by
        rw [← map_minusAction, ← map_kron_CD]
        exact map_intertwiner _ _ _ (hφ _ _)
    have hvan := Vanish.vanish_general l (sigmaK hp hq C D) hσ
      (fun k => Vanish.minusM (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k)) φ' hφ' (toUS g)
      (fun x => Vanish.Em (emb hp hq) x.fst.snd x.snd.snd) (fun x => w ⟨x.fst.fst, x.snd.fst⟩) h hint
      (fun k => Vanish.integrand_minus (emb hp hq) (rA hp hq A k) (rB hp hq B k) (kmat k) G0
        (kmat_isBlockDiag hp hq k) (kmat_mul_star k) _ w)
    funext x
    apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
    rw [complexHom_apply]
    have e : (fun y => complexHom N (complexRightDerivative hG hc hR (fB hp hq A B l w)
        (isSmooth_fB hp hq A B l hA hB w hG hc)
        (elementary (emb hp hq (Sum.inl y.fst.snd)) (emb hp hq (Sum.inr y.snd.snd))) g ⟨y.fst.fst, y.snd.fst⟩)) =
        fun y => ∫ k, h y k ∂haarK (sgn p q) := by
      funext y
      rw [complexHom_crd hp hq A B hA hB l, theta_Em]
      rfl
    rw [e]
    exact (congrFun hvan x).trans (map_zero (complexHom N)).symm

/-- **The equations.** -/
theorem satisfiesEquations_fB (ha : IsDominant a) (hb : IsDominant b)
    (hgap : TheoryLayer.DiscreteSeries.HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b)
    (w : Pair JA JB → ℂ) (hG : IsMatrixGroup (unitaryPQ N p q))
    (hc : TheoryLayer.FunctionsOnGroups.IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q)) :
    TheoryLayer.DiscreteSeries.SatisfiesEquations hG hc hR a b A B
      (fB hp hq A B (Param.param (BookParam.sval hp hq a b)) w) (isSmooth_fB hp hq A B _ hA hB w hG hc) :=
  fun g => ⟨fun i j hxy JC JD _ _ C D hC hD hCi hCw hDi hDw φ hφ =>
      plus_part hp hq A B hA hB a b ha hb hgap w hG hc hR g i j hxy C D hC hD hCi hCw hDi hDw φ hφ,
    fun i j hyx JC JD _ _ C D hC hD hCi hCw hDi hDw φ hφ =>
      minus_part hp hq A B hA hB a b ha hb hgap w hG hc hR g i j hyx C D hC hD hCi hCw hDi hDw φ hφ⟩

end Main

end TheoryLayer.Proofs.DiscreteSeries.Equations
