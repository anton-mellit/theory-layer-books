import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.KernelMath
import TheoryLayer.Proofs.DiscreteSeries.Existence
import TheoryLayer.Proofs.DiscreteSeries.Solutions
import TheoryLayer.Proofs.DiscreteSeries.KTypes
import TheoryLayer.Proofs.FunctionsOnPowers.Square
import TheoryLayer.Proofs.FunctionsOnGroups.Integral

/-!
# The kernel and the reproducing formula (book level)

Untrusted proof code for the claim `KernelExists` (`kernelExists`) of the book `TheoryLayer.Drafts.DiscreteSeries`,
and for its conjectures `KernelExistsUnique` (`kernelExistsUnique_of_core`) and `ReproducingFormula`
(`reproducingFormula_of_core`) under the hypothesis `Core`, for the gap `2000 n³`.

* **The data.** `l = 2λ` is the parameter of `(a | b)` (`lpar`); the book's gap `2000 n³` gives it the gap
  `500 n³ + A` of the compact edition with `A = 500 n³` (`hasLargeGap`), and its lowest `K`-type is `(a | b)`
  (`lowestKType_eq`). `τ = A ⊗ B` (`tau`) has scalar commutant (`isKRep_tau`, from the Schur models of `A` and `B` and
  Schur's lemma for a tensor product, `scalar_of_kron`), and the Schur models give `w`, `ℓ` with
  `ℓ(τ(k) w) = m_Λ(k)` (`exists_coef`).
* **Transport.** `ofUS'`, `Ftr` (functions), `Fm` (kernels), `ofFm`: between the book's `U(p,q)` and `U(diag ε)`;
  the Haar measures differ by a positive factor (`exists_haar_transport`). Continuity, square integrability and
  covariance of a solution transport (`continuous_Ftr`, `memLp_Ftr`, `cov_Ftr`).
* **The realization in the discrete series** (`Core`, stated here as a hypothesis and proved as `Rigidity.core` in
  `DiscreteSeries/Rigidity`): the `ℓ`-coefficient of every solution is fixed by the discrete series projector. With
  it, a solution is `IsGood` (`isGood_Ftr`).
* **Existence** (`isKernel_F₀`): `F₀ = s⁻¹ G` of `KernelMath`. Its columns are finite combinations of
  left translates of the existence proof's solution `fB` (`isSolution_combination`), so they are solutions by the
  claims `SolutionsSubspace` and `SolutionsLeftInvariant` (their proofs).
* **Uniqueness** (`isKernel_unique`, given `Core`): `eq_zero_of_good'` applied to the difference of two kernels.
* **The reproducing formula** (`reproduce_F₀`, given `Core`): `integral_Gvec`, transported to the book's Haar measure, and the
  bridge `exists_isIntegral_iff` of `FunctionsOnGroups/Integral.lean`; the constant is
  `c = a β s⁻¹ deg⁻¹ / dim` (`a` from `H = a · ∫`, `β` from the transport of Haar measures).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Kernel

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ maxCompact IsUpperBlock IsLowerBlock kron IsSolution IsKernel)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix unitarySet)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp IsClosedMatrix haarG mat)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Construction
open TheoryLayer.Proofs.DiscreteSeries.KernelMath
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat fvec goodSet)
open MeasureTheory ComplexConjugate Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

/-! ## Schur's lemma for a tensor product (Mathlib only) -/

/-- **Schur's lemma for a tensor product**: a matrix commuting with all `P ⊗ 1` and `1 ⊗ Q`, `P` and `Q` in
families with scalar commutants, is a scalar. -/
theorem scalar_of_kron {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype (Pair dA dB)] (𝒜 : Set (Matrix dA dA ℂ)) (ℬ : Set (Matrix dB dB ℂ))
    (hA : ∀ C : Matrix dA dA ℂ, (∀ P ∈ 𝒜, C * P = P * C) → ∃ c : ℂ, C = c • (1 : Matrix dA dA ℂ))
    (hB : ∀ C : Matrix dB dB ℂ, (∀ Q ∈ ℬ, C * Q = Q * C) → ∃ c : ℂ, C = c • (1 : Matrix dB dB ℂ))
    (M : Matrix (Pair dA dB) (Pair dA dB) ℂ)
    (h1 : ∀ Q ∈ ℬ, M * kronC 1 Q = kronC 1 Q * M) (h2 : ∀ P ∈ 𝒜, M * kronC P 1 = kronC P 1 * M) :
    ∃ c : ℂ, ∀ x y, M x y = if x = y then c else 0 := by
  classical
  by_cases hdB : IsEmpty dB
  · exact ⟨0, fun x => isEmptyElim x.snd⟩
  obtain ⟨b₀⟩ : Nonempty dB := not_isEmpty_iff.1 hdB
  -- the blocks of `M` are scalars
  have hblk : ∀ a a' : dA, ∃ c : ℂ, ∀ b b', M ⟨a, b⟩ ⟨a', b'⟩ = if b = b' then c else 0 := by
    intro a a'
    obtain ⟨c, hc⟩ := hB (Matrix.of fun b b' => M ⟨a, b⟩ ⟨a', b'⟩) fun Q hQ => by
      ext b b'
      have := congrFun (congrFun (h1 Q hQ) ⟨a, b⟩) ⟨a', b'⟩
      simp only [Matrix.mul_apply, sum_pair, kronC, Matrix.one_apply] at this
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at this
      simp only [Matrix.mul_apply, Matrix.of_apply]
      simpa [Finset.sum_comm (γ := dA), mul_comm] using this
    refine ⟨c, fun b b' => ?_⟩
    have := congrFun (congrFun hc b) b'
    simpa [Matrix.one_apply] using this
  choose cf hcf using hblk
  obtain ⟨c, hc⟩ := hA (Matrix.of cf) fun P hP => by
    ext a a'
    have := congrFun (congrFun (h2 P hP) ⟨a, b₀⟩) ⟨a', b₀⟩
    simp only [Matrix.mul_apply, sum_pair, kronC, Matrix.one_apply, hcf] at this
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at this
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simpa [mul_comm] using this
  refine ⟨c, fun x y => ?_⟩
  rw [show M x y = M ⟨x.fst, x.snd⟩ ⟨y.fst, y.snd⟩ from rfl, hcf]
  have := congrFun (congrFun hc x.fst) y.fst
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at this
  rw [this]
  by_cases h : x = y
  · subst h; simp
  · by_cases h' : x.fst = y.fst
    · have : x.snd ≠ y.snd := fun e => h (by cases x; cases y; simp_all)
      simp [h, h', this]
    · simp [h, h']

/-! ## The representation `τ = A ⊗ B` has scalar commutant -/

section Tau

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

theorem tau_one (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) :
    tau hp hq A B 1 = 1 := by
  classical
  unfold tau
  rw [rA_one hp hq A hA, rB_one hp hq B hB]
  exact kronC_one

/-- A Schur model with scalar commutant. -/
theorem scalar_of_model {m : N.Z} [TheoryLayer.Sets.Finite (Index N m)] {d : Type} [Fintype d] [DecidableEq d]
    (S : Matrix (Index N m) (Index N m) ℂ → Matrix d d ℂ)
    (hirr : ∀ V : Submodule ℂ (d → ℂ), (∀ M ∈ unitarySet (Index N m), ∀ v ∈ V, S M *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (C : Matrix d d ℂ) (hC : ∀ P ∈ {P | ∃ M ∈ unitarySet (Index N m), P = S M}, C * P = P * C) :
    ∃ c : ℂ, C = c • (1 : Matrix d d ℂ) :=
  scalar_of_irred (fun M : unitarySet (Index N m) => S M.1)
    (fun V hV => hirr V fun M hM v hv => hV ⟨M, hM⟩ v hv) C fun M => hC _ ⟨M.1, M.2, rfl⟩

theorem one_mem_unitarySet {I : Type} [Fintype I] [DecidableEq I] : (1 : Matrix I I ℂ) ∈ unitarySet I := by
  show star (1 : Matrix I I ℂ) * 1 = 1
  rw [star_one, Matrix.one_mul]

/-- **`τ` is a representation of `K` with scalar commutant**, from the Schur models of `A` and `B`. -/
theorem isKRep_tau (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) {a : Weight N p} {b : Weight N q}
    (ha : IsDominant a) (hb : IsDominant b) (hAi : IsIrreducible N A) (hAw : HasHighestWeight A hA a)
    (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b) : IsKRep (tau hp hq A B) := by
  classical
  obtain ⟨dA, _, _, SA, TA, TA', ℓA, uA, hTA, hTA', hintA, -, honeA, -, -, -, hirrA⟩ :=
    Model.exists_model A hA hAi a ha hAw
  obtain ⟨dB, _, _, SB, TB, TB', ℓB, uB, hTB, hTB', hintB, -, honeB, -, -, -, hirrB⟩ :=
    Model.exists_model B hB hBi b hb hBw
  let _ : Fintype (Pair dA dB) := Fintype.ofEquiv _ (TheoryLayer.Proofs.Sets.pairEquiv dA dB).symm
  set e := emb hp hq
  let S : maxCompactU (sgn p q) → Matrix (Pair dA dB) (Pair dA dB) ℂ := fun k =>
    kronC (SA (blk₁ e (kmat k))) (SB (blk₂ e (kmat k)))
  set T := kronC TA TB
  set T' := kronC TA' TB'
  have hTT : T' * T = 1 := by rw [kronC_mul, hTA, hTB, kronC_one]
  have hTT' : T * T' = 1 := by rw [kronC_mul, hTA', hTB', kronC_one]
  have hρS : ∀ k, tau hp hq A B k * T = T * S k := by
    intro k
    unfold tau rA rB
    rw [kronC_mul, kronC_mul, hintA _ (blk₁_mem_unitarySet hp hq k), hintB _ (blk₂_mem_unitarySet hp hq k)]
  have hS : ∀ k, S k = T' * tau hp hq A B k * T := fun k => by
    rw [Matrix.mul_assoc, hρS, ← Matrix.mul_assoc, hTT, Matrix.one_mul]
  refine ⟨continuous_tau hp hq A B hA hB, tau_one hp hq A B hA hB, tau_mul hp hq A B hA hB, fun M hM => ?_⟩
  have hM' : ∀ k, (T' * M * T) * S k = S k * (T' * M * T) := by
    intro k
    rw [hS]
    calc T' * M * T * (T' * tau hp hq A B k * T) = T' * M * (T * T') * tau hp hq A B k * T := by
          simp only [Matrix.mul_assoc]
      _ = T' * (M * tau hp hq A B k) * T := by rw [hTT']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = T' * (tau hp hq A B k * M) * T := by rw [hM k]
      _ = T' * tau hp hq A B k * (T * T') * M * T := by rw [hTT']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = T' * tau hp hq A B k * T * (T' * M * T) := by simp only [Matrix.mul_assoc]
  have hε₁ := sgn_inl (N := N) hp hq
  have hε₂ := sgn_inr (N := N) hp hq
  obtain ⟨c, hc⟩ := scalar_of_kron {P | ∃ M ∈ unitarySet (Index N p), P = SA M}
    {Q | ∃ M ∈ unitarySet (Index N q), Q = SB M} (scalar_of_model SA hirrA) (scalar_of_model SB hirrB)
    (T' * M * T)
    (fun Q ⟨y, hy, hQ⟩ => by
      have := hM' (KTypes.blkElem e hε₁ hε₂ (one_mem_unitarySet (I := Index N p)) hy)
      have hb1 : blk₁ e (kmat (KTypes.blkElem e hε₁ hε₂ (one_mem_unitarySet (I := Index N p)) hy)) = 1 :=
        (KTypes.blk_blkMat e _ _).1
      have hb2 : blk₂ e (kmat (KTypes.blkElem e hε₁ hε₂ (one_mem_unitarySet (I := Index N p)) hy)) = y :=
        (KTypes.blk_blkMat e _ _).2
      simp only [S] at this
      rw [hb1, hb2, honeA] at this
      rw [hQ]; exact this)
    (fun P ⟨x, hx, hP⟩ => by
      have := hM' (KTypes.blkElem e hε₁ hε₂ hx (one_mem_unitarySet (I := Index N q)))
      have hb1 : blk₁ e (kmat (KTypes.blkElem e hε₁ hε₂ hx (one_mem_unitarySet (I := Index N q)))) = x :=
        (KTypes.blk_blkMat e _ _).1
      have hb2 : blk₂ e (kmat (KTypes.blkElem e hε₁ hε₂ hx (one_mem_unitarySet (I := Index N q)))) = 1 :=
        (KTypes.blk_blkMat e _ _).2
      simp only [S] at this
      rw [hb1, hb2, honeB] at this
      rw [hP]; exact this)
  refine ⟨c, ?_⟩
  have hc' : T' * M * T = c • (1 : Matrix (Pair dA dB) (Pair dA dB) ℂ) := by
    ext x y
    rw [hc, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  calc M = T * (T' * M * T) * T' := by
        simp only [← Matrix.mul_assoc, hTT', Matrix.one_mul]
        rw [Matrix.mul_assoc, hTT', Matrix.mul_one]
    _ = c • (1 : Matrix (Pair JA JB) (Pair JA JB) ℂ) := by
        rw [hc', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hTT']

end Tau

/-! ## The parameter, the gap and the coefficient -/

section Param

open TheoryLayer.DiscreteSeries (HasGap)

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q) (a : Weight N p) (b : Weight N q)

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem reproGap_eq : intEquiv N.Z (TheoryLayer.DiscreteSeries.reproducingGap N p q) =
    2000 * (intEquiv N.Z p + intEquiv N.Z q) ^ 3 := by
  show intEquiv N.Z ((1 + 1) * (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) *
    (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) * (p + q) * (p + q) * (p + q)) = _
  simp only [map_mul, map_add, map_one]
  ring

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
/-- The book's gap condition is monotone in the gap. -/
theorem hasGap_mono {g g' : N.Z} (h : intEquiv N.Z g' ≤ intEquiv N.Z g) (hgap : HasGap g a b) : HasGap g' a b := by
  intro i j
  have hgg : g' ≤ g := (map_le_map_iff (intEquiv N.Z)).1 h
  rcases hgap i j with h1 | h1
  · left
    have := (le_def _ _).1 h1
    refine (le_def _ _).2 ?_
    show TheoryLayer.DiscreteSeries.rowX a i + g' ≤ TheoryLayer.DiscreteSeries.rowY b j
    have e : (Arithmetic.add (TheoryLayer.DiscreteSeries.rowX a i) g : N.Z) =
      TheoryLayer.DiscreteSeries.rowX a i + g := rfl
    rw [e] at this
    linarith
  · right
    have := (le_def _ _).1 h1
    refine (le_def _ _).2 ?_
    show TheoryLayer.DiscreteSeries.rowY b j + g' ≤ TheoryLayer.DiscreteSeries.rowX a i
    have e : (Arithmetic.add (TheoryLayer.DiscreteSeries.rowY b j) g : N.Z) =
      TheoryLayer.DiscreteSeries.rowY b j + g := rfl
    rw [e] at this
    linarith

include hp hq in
omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem largeGap_le_reproGap : intEquiv N.Z (TheoryLayer.DiscreteSeries.largeGap N p q) ≤
    intEquiv N.Z (TheoryLayer.DiscreteSeries.reproducingGap N p q) := by
  have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp; rwa [map_zero] at this
  have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq; rwa [map_zero] at this
  rw [BookParam.largeGap_eq, reproGap_eq]
  have h1 : (1 : ℤ) ≤ intEquiv N.Z p + intEquiv N.Z q := by omega
  nlinarith [sq_nonneg (intEquiv N.Z p + intEquiv N.Z q)]

/-- The parameter `l = 2λ` of `(a | b)`. -/
abbrev lpar : HCParam (sgn p q) := Param.param (BookParam.sval hp hq a b)

/-- The number `A = 500 n³` of the gap `500 n³ + A`. -/
abbrev Agap (N : NumberSystem) (p q : N.Z) [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] : ℕ :=
  500 * Fintype.card (Idx N p q) ^ 3

/-- **The gap `2000 n³` of the book gives `l` the large gap `500 n³ + A` with `A = 500 n³`.** -/
theorem hasLargeGap (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b) :
    (lpar hp hq a b).HasLargeGap (Agap N p q) := by
  have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp; rwa [map_zero] at this
  have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq; rwa [map_zero] at this
  have hg : 2 ≤ intEquiv N.Z (TheoryLayer.DiscreteSeries.reproducingGap N p q) := by
    rw [reproGap_eq]; nlinarith [sq_nonneg (intEquiv N.Z p + intEquiv N.Z q)]
  have h := Param.hasGap_param (BookParam.two_le_abs_sval hp hq a b ha hb hgap hg)
    (intEquiv N.Z (TheoryLayer.DiscreteSeries.reproducingGap N p q))
    (fun r r' h => BookParam.gap_le_abs_sval hp hq a b hgap (by omega) r r' h)
  refine h.mono (le_of_eq ?_)
  have hcard := BookParam.card_idx (N := N) (p := p) (q := q) hp hq
  rw [reproGap_eq]
  unfold gapThreshold Agap
  have e : ((Fintype.card (Idx N p q) : ℤ) : ℝ) = (intEquiv N.Z p + intEquiv N.Z q : ℤ) := by rw [hcard]
  push_cast at e ⊢
  rw [e]
  ring

theorem lowestKType_eq (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b) :
    (lpar hp hq a b).lowestKType = BookParam.muval hp hq a b :=
  BookParam.lowestKType_sval hp hq a b ha hb (hasGap_mono a b (largeGap_le_reproGap hp hq) hgap)

end Param

/-! ## The coefficient -/

section Coef

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

/-- **Vectors `w`, `ℓ` with `ℓ(τ(k) w) = m_Λ(k)`**, from the Schur models of `A` and `B`. -/
theorem exists_coef (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) {a : Weight N p} {b : Weight N q}
    (ha : IsDominant a) (hb : IsDominant b) (hAi : IsIrreducible N A) (hAw : HasHighestWeight A hA a)
    (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b) (l : HCParam (sgn p q))
    (hΛ : l.lowestKType = BookParam.muval hp hq a b) :
    ∃ w ℓ : Pair JA JB → ℂ, IsCoef l (tau hp hq A B) w ℓ := by
  classical
  obtain ⟨dA, _, _, SA, TA, TA', ℓA, uA, hTA, -, hintA, -, -, hcoefA, -, -, -⟩ :=
    Model.exists_model A hA hAi a ha hAw
  obtain ⟨dB, _, _, SB, TB, TB', ℓB, uB, hTB, -, hintB, -, -, hcoefB, -, -, -⟩ :=
    Model.exists_model B hB hBi b hb hBw
  let _ : Fintype (Pair dA dB) := Fintype.ofEquiv _ (TheoryLayer.Proofs.Sets.pairEquiv dA dB).symm
  let S : maxCompactU (sgn p q) → Matrix (Pair dA dB) (Pair dA dB) ℂ := fun k =>
    kronC (SA (blk₁ (emb hp hq) (kmat k))) (SB (blk₂ (emb hp hq) (kmat k)))
  have hTT : kronC TA' TB' * kronC TA TB = 1 := by rw [kronC_mul, hTA, hTB, kronC_one]
  have hρS : ∀ k, tau hp hq A B k * kronC TA TB = kronC TA TB * S k := by
    intro k
    unfold tau rA rB
    rw [kronC_mul, kronC_mul, hintA _ (blk₁_mem_unitarySet hp hq k), hintB _ (blk₂_mem_unitarySet hp hq k)]
  have hcoef : ∀ k, tensV ℓA ℓB ⬝ᵥ (S k *ᵥ tensV uA uB) = weightMinors l.lowestKType (kmat k) := by
    intro k
    rw [dot_kronC, hcoefA _ (Construction.det_ne_zero_of_unitarySet (blk₁_mem_unitarySet hp hq k)),
      hcoefB _ (Construction.det_ne_zero_of_unitarySet (blk₂_mem_unitarySet hp hq k)), hΛ,
      TheoryLayer.Proofs.DiscreteSeries.Coefficient.weightMinors_block (emb hp hq) _ (kmat k)
        (kmat_isBlockDiag hp hq k) (Psi.det_kmat_ne_zero k)]
    simp only [BookParam.muval_inl, BookParam.muval_inr]
    rfl
  refine ⟨kronC TA TB *ᵥ tensV uA uB, tensV ℓA ℓB ᵥ* kronC TA' TB', fun k => ?_⟩
  rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [Matrix.mul_assoc (kronC TA' TB') (tau hp hq A B k) (kronC TA TB), hρS, ← Matrix.mul_assoc, hTT,
    Matrix.one_mul, hcoef]

end Coef

/-! ## Transport between the book's `U(p,q)` and `U(diag ε)` -/

section Transport

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)]

/-- An element of `U(diag ε)` as an element of the book's `U(p,q)`. -/
def ofUS' (u : USign (sgn p q)) : Elem (unitaryPQ N p q) :=
  ⟨ofMatrix N u.1.1, (mem_unitaryPQ_iff' _).2 (by rw [toMatrix_ofMatrix]; exact u.2)⟩

theorem toMatrix_ofUS' (u : USign (sgn p q)) : toMatrix N (ofUS' (N := N) u).val = u.1.1 := toMatrix_ofMatrix N _

theorem toUS_ofUS' (u : USign (sgn p q)) : toUS (ofUS' (N := N) u) = u :=
  Subtype.ext (Units.ext (toMatrix_ofMatrix N _))

theorem ofUS'_toUS (g : Elem (unitaryPQ N p q)) : ofUS' (toUS g) = g :=
  Elem.ext' (toMatrix_injective N (toMatrix_ofMatrix N _))

theorem toUS_product (g h : Elem (unitaryPQ N p q)) (gh : Elem (unitaryPQ N p q))
    (e : gh.val = product g.val h.val) : toUS gh = toUS g * toUS h := by
  apply Subtype.ext; apply Units.ext
  show toMatrix N gh.val = toMatrix N g.val * toMatrix N h.val
  rw [e, toMatrix_product]

/-- **A book function as a Mathlib function on `U(diag ε)`.** -/
def Ftr {J : Type} (f : Elem (unitaryPQ N p q) → J → N.C) (u : USign (sgn p q)) : J → ℂ :=
  fun v => complexHom N (f (ofUS' u) v)

theorem Ftr_toUS {J : Type} (f : Elem (unitaryPQ N p q) → J → N.C) (g : Elem (unitaryPQ N p q)) :
    Ftr f (toUS g) = fun v => complexHom N (f g v) := by
  unfold Ftr; rw [ofUS'_toUS]

variable (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q))

/-- **The Haar measures correspond**: `∫ φ(Φ g) d haarG = β ∫ φ`, with `Φ : U(p,q) → U(diag ε)`. -/
theorem exists_haar_transport : ∃ β : ℝ, 0 < β ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : USign (sgn p q) → E), (Integrable φ volume ↔ Integrable (fun g => φ (L2.grpEquiv hG hc g)) (haarG hG hc)) ∧
      ∫ g, φ (L2.grpEquiv hG hc g) ∂haarG hG hc = β • ∫ u, φ u := by
  set Φ := L2.grpEquiv hG hc
  have : (Measure.map Φ (haarG hG hc)).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ Φ
  set μ₁ := Measure.map Φ (haarG hG hc)
  have hv := Measure.isMulLeftInvariant_eq_smul (volume : Measure (USign (sgn p q))) μ₁
  set c := (volume : Measure (USign (sgn p q))).haarScalarFactor μ₁
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv
    exact (NeZero.ne (volume : Measure (USign (sgn p q)))) hv
  have hcpos : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.2 hc0
  refine ⟨(c : ℝ)⁻¹, inv_pos.2 hcpos, fun φ => ⟨?_, ?_⟩⟩
  · rw [hv, ENNReal.smul_def, integrable_smul_measure (by exact_mod_cast hc0) ENNReal.coe_ne_top]
    exact integrable_map_equiv Φ.toHomeomorph.toMeasurableEquiv φ
  · rw [hv, integral_smul_nnreal_measure]
    have e : ∫ u, φ u ∂μ₁ = ∫ g, φ (Φ g) ∂haarG hG hc :=
      integral_map_equiv Φ.toHomeomorph.toMeasurableEquiv φ
    rw [e, NNReal.smul_def, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]

end Transport

/-! ## Transport of solutions and kernels -/

section Solutions

open TheoryLayer.DiscreteSeries (IsCovariant)

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

/-- An element of the compact edition's `K` as an element of the book's `K`. -/
def ofK (k : maxCompactU (sgn p q)) : Elem (maxCompact N p q) :=
  ⟨ofMatrix N (kmat k), (mem_unitaryPQ_iff' _).2 (by rw [toMatrix_ofMatrix]; exact k.1.2), fun r s h => by
    have hk := mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2)
    have h0 : kmat k r s = 0 := hk r s ((sgn_ne_iff r s).2 h)
    apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
    have := congrFun (congrFun (toMatrix_ofMatrix N (kmat k)) r) s
    rw [toMatrix_apply] at this
    rw [this, h0]
    exact (map_zero (complexHom N)).symm⟩

theorem toK_ofK (k : maxCompactU (sgn p q)) : toK (ofK (N := N) k) = k := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  show toMatrix N (ofMatrix N (kmat k)) = kmat k
  rw [toMatrix_ofMatrix]

theorem isUpperBlock_ofK (k : maxCompactU (sgn p q)) :
    IsUpperBlock (ofK k).val (TheoryLayer.Proofs.LieAlgebra.toU N (blk₁_mem_unitarySet hp hq k)).val := by
  intro i i' r r' hr hr'
  have e1 : r = emb hp hq (Sum.inl i) := Elem.ext' hr
  have e2 : r' = emb hp hq (Sum.inl i') := Elem.ext' hr'
  subst e1 e2
  rfl

theorem isLowerBlock_ofK (k : maxCompactU (sgn p q)) :
    IsLowerBlock (ofK k).val (TheoryLayer.Proofs.LieAlgebra.toU N (blk₂_mem_unitarySet hp hq k)).val := by
  intro j j' r r' hr hr'
  have e1 : r = emb hp hq (Sum.inr j) := Elem.ext' hr
  have e2 : r' = emb hp hq (Sum.inr j') := Elem.ext' hr'
  subst e1 e2
  rfl

theorem toMatrix_kron_ofK (k : maxCompactU (sgn p q)) :
    (Matrix.of fun x y => complexHom N (kron
      (A (TheoryLayer.Proofs.LieAlgebra.toU N (blk₁_mem_unitarySet hp hq k)))
      (B (TheoryLayer.Proofs.LieAlgebra.toU N (blk₂_mem_unitarySet hp hq k))) x y)) = tau hp hq A B k := by
  rw [toMatrix_kron]
  have e1 := toMatrix_upper hp hq A (ofK k) _ (isUpperBlock_ofK hp hq k)
  have e2 := toMatrix_lower hp hq B (ofK k) _ (isLowerBlock_ofK hp hq k)
  rw [toK_ofK] at e1 e2
  unfold tau
  rw [← e1, ← e2]
  rfl

theorem ofUS'_mul (u v : USign (sgn p q)) :
    (ofUS' (N := N) (u * v)).val = product (ofUS' u).val (ofUS' v).val := by
  apply toMatrix_injective N
  rw [toMatrix_product, toMatrix_ofUS', toMatrix_ofUS', toMatrix_ofUS']
  rfl

theorem ofUS'_mul_k (u : USign (sgn p q)) (k : maxCompactU (sgn p q)) :
    (ofUS' (N := N) (u * (k : USign (sgn p q)))).val = product (ofUS' u).val (ofK (N := N) k).val := by
  apply toMatrix_injective N
  rw [toMatrix_product, toMatrix_ofUS', toMatrix_ofUS']
  show _ = _ * toMatrix N (ofMatrix N (kmat k))
  rw [toMatrix_ofMatrix]
  rfl

theorem ofUS'_k_mul (k : maxCompactU (sgn p q)) (u : USign (sgn p q)) :
    (ofUS' (N := N) ((k : USign (sgn p q)) * u)).val = product (ofK (N := N) k).val (ofUS' u).val := by
  apply toMatrix_injective N
  rw [toMatrix_product, toMatrix_ofUS', toMatrix_ofUS']
  show _ = toMatrix N (ofMatrix N (kmat k)) * _
  rw [toMatrix_ofMatrix]
  rfl

/-- **Covariance, transported.** -/
theorem cov_Ftr {f : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hcov : IsCovariant A B f)
    (g : USign (sgn p q)) (k : maxCompactU (sgn p q)) : tau hp hq A B k *ᵥ Ftr f (g * k) = Ftr f g := by
  have h := hcov (ofUS' g) (ofUS' (g * k)) (ofK k) _ _ (ofUS'_mul_k g k) (isUpperBlock_ofK hp hq k)
    (isLowerBlock_ofK hp hq k)
  funext x
  have h' := congrArg (fun v => complexHom N (v x)) h
  rw [Construction.complexHom_apply, toMatrix_kron_ofK] at h'
  exact h'

variable (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q))

include hG hc in
theorem Ftr_eq_comp {J : Type} (f : Elem (unitaryPQ N p q) → J → N.C) :
    Ftr f = fun u v => complexHom N (f ((L2.grpEquiv hG hc).symm u : Grp hG hc) v) := rfl

include hG hc in
theorem continuous_Ftr {J : Type} {f : Elem (unitaryPQ N p q) → J → N.C}
    (hf : TheoryLayer.FunctionsOnGroups.IsContinuousFunction N f) : Continuous (Ftr f) := by
  rw [Ftr_eq_comp hG hc]
  have h := (TheoryLayer.Proofs.FunctionsOnGroups.isContinuousFunction_iff hG hc f).1 hf
  exact continuous_pi fun v => (h v).comp (L2.grpEquiv hG hc).symm.continuous

include hG hc in
theorem memLp_Ftr {J : Type} [Fintype J] {f : Elem (unitaryPQ N p q) → J → N.C}
    (hf : TheoryLayer.FunctionsOnGroups.IsSquareIntegrable f) : MemLp (Ftr f) 2 volume := by
  have hcont := continuous_Ftr hG hc hf.1
  obtain ⟨β, -, hβ⟩ := exists_haar_transport hG hc
  refine MemLp.of_eval fun v => ?_
  have hcv : Continuous fun u => Ftr f u v := (continuous_apply v).comp hcont
  refine (memLp_two_iff_integrable_sq_norm hcv.aestronglyMeasurable).2 ?_
  refine ((hβ fun u => ‖Ftr f u v‖ ^ 2).1).2 ?_
  have h := TheoryLayer.Proofs.FunctionsOnPowers.integrable_normSq_of_isSquareIntegrable hG hc hf v
  refine h.congr (Filter.Eventually.of_forall fun g => ?_)
  show Complex.normSq (complexHom N (f g v)) =
    ‖complexHom N (f (ofUS' (toUS (g : Elem (unitaryPQ N p q)))) v)‖ ^ 2
  erw [ofUS'_toUS]
  rw [Complex.normSq_eq_norm_sq]

end Solutions

/-! ## The remaining gap: the projector fixes every solution -/

section Core

open TheoryLayer.DiscreteSeries (HasGap)

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

end Core

/-- **The realization of the solutions in the discrete series** (a hypothesis of the uniqueness of the kernel and of
the reproducing formula in this file; proved as `Rigidity.core` in `DiscreteSeries/Rigidity`, along the lines below).
For the gap `2000 n³`, every solution `f` has its `ℓ`-coefficient
`φ(x) = ℓ(f(x))`, for the functional `ℓ` with `ℓ(τ(k) w) = m_Λ(k)` (the highest weight coefficient of `τ = A ⊗ B`),
fixed by the discrete series projector of `-λ`: `∫_G e_{-λ}(y) φ(x y) dy = φ(x)` with `e_{-λ} = deg ψ_λ`
(`HCParam.dsKernel`), on the compact edition's `U(diag ε)` with its Haar measure `volume`.

This is the analytic content of Schmid's theorem (the square-integrable kernel of Schmid's operator is the discrete
series): the first-order equations give the Casimir eigenvalue `|λ|² − |ρ|²` on `φ`, which is right `K`-highest of
weight `−Λ`; mollifying `φ` on the right by `Ad(K)`-invariant bumps gives smooth vectors of the right regular
representation on `L²`, and the rigidity theorem of the compact edition
(`integratedRep_fix_of_isKHighest`, `TheoryLayer.Proofs.Imported.Compact.Lib.DiscreteSeries.Rigidity.KernelFixes`) gives
the identity for the smoothed functions, and a limit gives it for `φ`. -/
def Core : Prop :=
  ∀ [TheoryLayer.DiscreteSeries.Claims1] (N : NumberSystem) (p q : N.Z)
    [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
    [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
    (JA JB : Type) [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
    (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C) (a : Weight N p) (b : Weight N q),
    IsDominant a → IsDominant b → TheoryLayer.DiscreteSeries.HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b →
    ∀ (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B), IsIrreducible N A → HasHighestWeight A hA a →
    IsIrreducible N B → HasHighestWeight B hB b →
    ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q))
      (hR : IsRealForm (unitaryPQ N p q)) (w ℓ : Pair JA JB → ℂ),
    IsCoef (lpar hp hq a b) (tau hp hq A B) w ℓ →
    ∀ f : Elem (unitaryPQ N p q) → Pair JA JB → N.C, IsSolution hG hc hR a b A B f → ∀ x : USign (sgn p q),
      ∫ y, (-(lpar hp hq a b)).dsKernel y * (ℓ ⬝ᵥ Ftr f (x * y)) = ℓ ⬝ᵥ Ftr f x

section Core

open TheoryLayer.DiscreteSeries (HasGap)

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

/-- **A solution, transported, is `IsGood`**, given `Core`. -/
theorem isGood_Ftr (hcore : Core) (a : Weight N p) (b : Weight N q) (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b)
    (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A)
    (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b)
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (w ℓ : Pair JA JB → ℂ) (hcoef : IsCoef (lpar hp hq a b) (tau hp hq A B) w ℓ)
    (f : Elem (unitaryPQ N p q) → Pair JA JB → N.C) (hf : IsSolution hG hc hR a b A B f) :
    IsGood (lpar hp hq a b) (tau hp hq A B) ℓ (Ftr f) := by
  obtain ⟨-, hsq, hcov, -⟩ := id hf
  exact ⟨continuous_Ftr hG hc hsq.1, memLp_Ftr hG hc hsq, cov_Ftr hp hq A B hcov,
    hcore N p q hp hq JA JB A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR w ℓ hcoef f hf⟩

end Core

/-! ## Kernels, transported -/

section Kernels

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)

/-- **A book kernel as a matrix-valued function on `U(diag ε)`.** -/
def Fm (F : Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C) (u : USign (sgn p q)) :
    Matrix (Pair JA JB) (Pair JA JB) ℂ :=
  Matrix.of fun x y => complexHom N (F (ofUS' u) x y)

theorem Fm_col (F : Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C) (u : USign (sgn p q)) (e : Pair JA JB) :
    Fm F u *ᵥ Pi.single e 1 = Ftr (fun g x => F g x e) u := by
  classical
  funext x
  simp [Fm, Ftr, mulVec, dotProduct, Pi.single_apply]

variable (hG : IsMatrixGroup (unitaryPQ N p q))

theorem ofUS'_mul_eq_lmul (h u : USign (sgn p q)) :
    ofUS' (N := N) (h * u) = TheoryLayer.Proofs.FunctionsOnGroups.Linear.lmul hG (ofUS' h) (ofUS' u) :=
  Elem.ext' (ofUS'_mul h u)

theorem Fm_translate_col (F : Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C) (h : USign (sgn p q))
    (e : Pair JA JB) :
    (fun y => Fm F (h * y) *ᵥ Pi.single e 1) =
      Ftr (fun g x => F (TheoryLayer.Proofs.FunctionsOnGroups.Linear.lmul hG (ofUS' h) g) x e) := by
  funext y
  rw [Fm_col]
  unfold Ftr
  rw [ofUS'_mul_eq_lmul hG]

variable (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))

theorem Fm_left {a : Weight N p} {b : Weight N q} {F : Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C}
    (hF : IsKernel hG hc hR a b A B F) (k : maxCompactU (sgn p q)) (g : USign (sgn p q)) :
    Fm F (k * g) * tau hp hq A B k = Fm F g := by
  have h := hF.2.2 (ofUS' g) (ofUS' ((k : USign (sgn p q)) * g)) (ofK k) _ _ (ofUS'_k_mul k g)
    (isUpperBlock_ofK hp hq k) (isLowerBlock_ofK hp hq k)
  have h' := congrArg (toMatrix N) h
  have e : toMatrix N (kron (A (TheoryLayer.Proofs.LieAlgebra.toU N (blk₁_mem_unitarySet hp hq k)))
      (B (TheoryLayer.Proofs.LieAlgebra.toU N (blk₂_mem_unitarySet hp hq k)))) = tau hp hq A B k :=
    toMatrix_kron_ofK hp hq A B k
  rw [toMatrix_product, e] at h'
  exact h'

theorem Fm_one {a : Weight N p} {b : Weight N q} {F : Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C}
    (hF : IsKernel hG hc hR a b A B F) : Fm F 1 = 1 := by
  classical
  have h := hF.1 (ofUS' 1) (by
    apply toMatrix_injective N
    rw [toMatrix_ofUS', TheoryLayer.Proofs.UnitaryGroup2.toMatrix_identity]
    rfl)
  have h' := congrArg (toMatrix N) h
  rw [TheoryLayer.Proofs.UnitaryGroup2.toMatrix_identity] at h'
  exact h'

end Kernels

/-! ## Uniqueness of the kernel -/

section Uniqueness

open TheoryLayer.DiscreteSeries (HasGap)

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)
  (a : Weight N p) (b : Weight N q) (ha : IsDominant a) (hb : IsDominant b)
  (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b)
  (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A)
  (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b)
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))

include hp hq ha hb hgap hAi hAw hBi hBw in
/-- The left translates of the columns of a kernel are `IsGood`. -/
theorem isGood_kernel_cols (hcore : Core) (w ℓ : Pair JA JB → ℂ) (hcoef : IsCoef (lpar hp hq a b) (tau hp hq A B) w ℓ)
    {F : Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C} (hF : IsKernel hG hc hR a b A B F)
    (h : USign (sgn p q)) (e : Pair JA JB) :
    IsGood (lpar hp hq a b) (tau hp hq A B) ℓ (fun y => Fm F (h * y) *ᵥ Pi.single e 1) := by
  rw [Fm_translate_col hG]
  have hs := Solutions.isSolution_lmul hG hc hR a b A B (ofUS' h) rfl (hF.2.1 e)
  exact isGood_Ftr hp hq A B hcore a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR w ℓ hcoef _ hs

include hp hq ha hb hgap hAi hAw hBi hBw in
/-- **Uniqueness of the kernel** (multiplicity one), from `eq_zero_of_good'`. -/
theorem isKernel_unique (hcore : Core) {F F' : Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C}
    (hF : IsKernel hG hc hR a b A B F) (hF' : IsKernel hG hc hR a b A B F') : F = F' := by
  obtain ⟨w, ℓ, hcoef⟩ := exists_coef hp hq A B hA hB ha hb hAi hAw hBi hBw (lpar hp hq a b)
    (lowestKType_eq hp hq a b ha hb hgap)
  have hτ := isKRep_tau hp hq A B hA hB ha hb hAi hAw hBi hBw
  have hgl := hasLargeGap hp hq a b ha hb hgap
  have := nonempty_idx (N := N) hp hq
  have hD := eq_zero_of_good' hgl hτ hcoef (D := Fm F - Fm F')
    (fun h j => by
      have e : (fun y => (Fm F - Fm F') (h * y) *ᵥ Pi.single j 1) =
          (fun y => Fm F (h * y) *ᵥ Pi.single j 1) - (fun y => Fm F' (h * y) *ᵥ Pi.single j 1) := by
        funext y; rw [Pi.sub_apply, Pi.sub_apply, sub_mulVec]
      rw [e]
      exact (isGood_kernel_cols hp hq A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR hcore w ℓ hcoef hF h j).sub hgl
        (isGood_kernel_cols hp hq A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR hcore w ℓ hcoef hF' h j))
    (fun k g => by
      simp only [Pi.sub_apply, Matrix.sub_mul, Fm_left hp hq A B hG hc hR hF, Fm_left hp hq A B hG hc hR hF'])
    (by simp [Fm_one A B hG hc hR hF, Fm_one A B hG hc hR hF'])
  funext g x y
  apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
  have := congrFun (congrFun (congrFun hD (toUS g)) x) y
  simp only [Pi.sub_apply, Matrix.sub_apply, Pi.zero_apply, Matrix.zero_apply, sub_eq_zero, Fm, Matrix.of_apply,
    ofUS'_toUS] at this
  exact this

end Uniqueness

/-! ## Existence of the kernel -/

section Existence

open TheoryLayer.DiscreteSeries (HasGap)
open TheoryLayer.Proofs.FunctionsOnGroups.Linear (lmul)

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)
  (a : Weight N p) (b : Weight N q)
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))

/-- **A finite combination of solutions is a solution.** -/
theorem isSolution_combination {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (F : ι → Elem (unitaryPQ N p q) → Pair JA JB → N.C) (hF : ∀ i ∈ s, IsSolution hG hc hR a b A B (F i))
    (f : Elem (unitaryPQ N p q) → Pair JA JB → N.C)
    (hf : ∀ g x, complexHom N (f g x) = ∑ i ∈ s, c i * complexHom N (F i g x)) :
    IsSolution hG hc hR a b A B f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have e : f = fun _ => TheoryLayer.Representations.zero N := by
      funext g x
      apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
      rw [hf g x, Finset.sum_empty]
      exact (map_zero (complexHom N)).symm
    rw [e]
    exact Solutions.isSolution_zero hG hc hR a b A B
  | insert i s hi ih =>
    let f₁ : Elem (unitaryPQ N p q) → Pair JA JB → N.C := fun g x =>
      (TheoryLayer.Proofs.Representations.complexEquiv N).symm (∑ j ∈ s, c j * complexHom N (F j g x))
    have h₁ : IsSolution hG hc hR a b A B f₁ :=
      ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)) f₁ fun g x =>
        TheoryLayer.Proofs.LieAlgebra.complexHom_symm _
    set c' := (TheoryLayer.Proofs.Representations.complexEquiv N).symm (c i)
    have h₂ : IsSolution hG hc hR a b A B (fun g x => c' * F i g x) :=
      Solutions.isSolution_smul hG hc hR a b A B c' rfl (hF i (Finset.mem_insert_self i s))
    refine Solutions.isSolution_add hG hc hR a b A B ?_ h₁ h₂
    funext g x
    apply TheoryLayer.Proofs.UnitaryGroup2.complexHom_injective N
    rw [hf g x, Finset.sum_insert hi]
    show _ = complexHom N (Arithmetic.add (f₁ g x) (Arithmetic.mul c' (F i g x)))
    rw [TheoryLayer.Proofs.LieAlgebra.complexHom_add, TheoryLayer.Proofs.LieAlgebra.complexHom_mul,
      TheoryLayer.Proofs.LieAlgebra.complexHom_symm, TheoryLayer.Proofs.LieAlgebra.complexHom_symm]
    ring

/-- `f_w` is the book's `fB`. -/
theorem fw_eq_fvec (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (w : Pair JA JB → ℂ)
    (l : HCParam (sgn p q)) (u : USign (sgn p q)) :
    fw l (tau hp hq A B) w u = fvec l (tau hp hq A B) w u.1.1 := by
  rw [Psi.fvec_eq_integral (continuous_tau hp hq A B hA hB) w (Psi.mem_goodSet l u)]
  rfl

/-- **`fB` is a solution** (the existence proof). -/
theorem isSolution_fB (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b)
    (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (w : Pair JA JB → ℂ) :
    IsSolution hG hc hR a b A B (fB hp hq A B (lpar hp hq a b) w) := by
  have := nonempty_idx (N := N) hp hq
  have hgl := hasLargeGap hp hq a b ha hb hgap
  exact ⟨isSmooth_fB hp hq A B _ hA hB w hG hc,
    isSquareIntegrable_fB hp hq A B _ hA hB w hgl (cexp_le (A := Agap N p q)) hG hc,
    isCovariant_fB hp hq A B _ hA hB w,
    Equations.satisfiesEquations_fB hp hq A B hA hB a b ha hb (hasGap_mono a b (largeGap_le_reproGap hp hq) hgap)
      w hG hc hR⟩

/-- `toUS (h g) = toUS h * toUS g`. -/
theorem toUS_lmul (h g : Elem (unitaryPQ N p q)) : toUS (lmul hG h g) = toUS h * toUS g :=
  toUS_product h g _ rfl

/-- The book's kernel from a matrix-valued function on `U(diag ε)`. -/
def ofFm (F : USign (sgn p q) → Matrix (Pair JA JB) (Pair JA JB) ℂ) :
    Elem (unitaryPQ N p q) → Pair JA JB → Pair JA JB → N.C :=
  fun g => ofMatrix N (F (toUS g))

theorem complexHom_ofFm (F : USign (sgn p q) → Matrix (Pair JA JB) (Pair JA JB) ℂ) (g : Elem (unitaryPQ N p q))
    (x y : Pair JA JB) : complexHom N (ofFm F g x y) = F (toUS g) x y := by
  have := congrFun (congrFun (toMatrix_ofMatrix N (F (toUS g))) x) y
  rwa [toMatrix_apply] at this


/-- **The kernel** `F = s⁻¹ G` with `G(g) = ∫_K ∫_K conj(ψ(k₁ g k₂)) τ(k₂) w ℓ τ(k₁)`, as a matrix-valued function on
`U(diag ε)`. -/
def F₀m (w ℓ : Pair JA JB → ℂ) (u : USign (sgn p q)) : Matrix (Pair JA JB) (Pair JA JB) ℂ :=
  (sval (lpar hp hq a b) (Pair JA JB))⁻¹ • Gfun (lpar hp hq a b) (tau hp hq A B) w ℓ u

/-- **The kernel exists**: `F = s⁻¹ G` (`F₀m`) is a kernel. Its columns are finite combinations of left translates of
the solution `fB` (`Gvec_column`), it is covariant on the left (`Gfun_left`), and `G(1) = s` (`Gvec_one'`). -/
theorem isKernel_F₀ (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b)
    (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A)
    (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b)
    (w ℓ : Pair JA JB → ℂ) (hcoef : IsCoef (lpar hp hq a b) (tau hp hq A B) w ℓ) :
    IsKernel hG hc hR a b A B (ofFm (F₀m hp hq A B a b w ℓ)) := by
  classical
  have hτ := isKRep_tau hp hq A B hA hB ha hb hAi hAw hBi hBw
  have hgl := hasLargeGap hp hq a b ha hb hgap
  have hg' : (lpar hp hq a b).HasGap (gapThreshold (Idx N p q) (Agap N p q)) := hgl
  set l := lpar hp hq a b
  set τ := tau hp hq A B
  set sv := sval l (Pair JA JB)
  have hF₀1 : F₀m hp hq A B a b w ℓ 1 = 1 := by
    by_cases hV : Fintype.card (Pair JA JB) = 0
    · have : IsEmpty (Pair JA JB) := Fintype.card_eq_zero_iff.1 hV
      exact Subsingleton.elim _ _
    have hs : sv ≠ 0 := div_ne_zero (by exact_mod_cast (kTypeNormSq_pos _).ne') (by exact_mod_cast hV)
    refine Matrix.ext_of_mulVec_single fun j => ?_
    show (sv⁻¹ • Gfun l τ w ℓ 1) *ᵥ Pi.single j 1 = _
    rw [smul_mulVec, Gfun_mulVec l w ℓ hτ, Gvec_one' hτ hg' hcoef, smul_smul, inv_mul_cancel₀ hs, one_smul,
      one_mulVec]
  refine ⟨fun g hg1 => ?_, fun e => ?_, fun g kg k kp kq hkg hkp hkq => ?_⟩
  · have hu : toUS g = 1 := Subtype.ext (Units.ext (by
      show toMatrix N g.val = 1
      rw [hg1, TheoryLayer.Proofs.UnitaryGroup2.toMatrix_identity]))
    apply toMatrix_injective N
    show toMatrix N (ofMatrix N (F₀m hp hq A B a b w ℓ (toUS g))) = _
    rw [toMatrix_ofMatrix, TheoryLayer.Proofs.UnitaryGroup2.toMatrix_identity, hu, hF₀1]
  · obtain ⟨c, hcol⟩ := Gvec_column hτ hcoef hg' (Pi.single e 1)
    refine isSolution_combination A B a b hG hc hR c.support
      (fun k => sv⁻¹ * (c k * (l.lowestKType.kTypeNormSq : ℂ)))
      (fun k g => fB hp hq A B l w (lmul hG (ofUS' ((k : USign (sgn p q)))⁻¹) g))
      (fun k _ => Solutions.isSolution_lmul hG hc hR a b A B _ rfl
        (isSolution_fB hp hq A B a b hG hc hR ha hb hgap hA hB w)) _ fun g x => ?_
    rw [complexHom_ofFm]
    show sv⁻¹ * Gvec l τ w ℓ (toUS g) (Pi.single e 1) x = _
    rw [hcol, Finsupp.sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, fB, Smooth.complexHom_ofF, fw_eq_fvec hp hq A B hA hB]
    have e2 : toMatrix N (lmul hG (ofUS' ((k : USign (sgn p q)))⁻¹) g).val =
        (((k : USign (sgn p q))⁻¹ * toUS g : USign (sgn p q))).1.1 := by
      rw [← toUS_val, toUS_lmul hG, toUS_ofUS']
    rw [e2]
    ring
  · apply toMatrix_injective N
    rw [toMatrix_product]
    show toMatrix N (ofMatrix N (F₀m hp hq A B a b w ℓ (toUS kg))) * _ =
      toMatrix N (ofMatrix N (F₀m hp hq A B a b w ℓ (toUS g)))
    rw [toMatrix_ofMatrix, toMatrix_ofMatrix]
    have e1 := toMatrix_upper hp hq A k kp hkp
    have e2 := toMatrix_lower hp hq B k kq hkq
    have e : toMatrix N (kron (A kp) (B kq)) = τ (toK k) := by
      have := toMatrix_kron (A kp) (B kq)
      show _ = kronC (rA hp hq A (toK k)) (rB hp hq B (toK k))
      rw [← e1, ← e2]
      exact this
    have hk : toUS kg = (toK k : USign (sgn p q)) * toUS g := toUS_product ⟨k.val, k.mem.1⟩ g kg hkg
    rw [e, hk]
    show (sv⁻¹ • Gfun l τ w ℓ ((toK k : USign (sgn p q)) * toUS g)) * τ (toK k) = sv⁻¹ • Gfun l τ w ℓ (toUS g)
    rw [Matrix.smul_mul, Gfun_left l w ℓ hτ]

include hp hq in
/-- **Existence of the kernel.** -/
theorem exists_isKernel (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b)
    (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A)
    (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b) :
    ∃ F, IsKernel hG hc hR a b A B F := by
  obtain ⟨w, ℓ, hcoef⟩ := exists_coef hp hq A B hA hB ha hb hAi hAw hBi hBw (lpar hp hq a b)
    (lowestKType_eq hp hq a b ha hb hgap)
  exact ⟨_, isKernel_F₀ hp hq A B a b hG hc hR ha hb hgap hA hB hAi hAw hBi hBw w ℓ hcoef⟩

end Existence

/-! ## The reproducing formula -/

section Reproducing

open TheoryLayer.DiscreteSeries (HasGap)
open TheoryLayer.FunctionsOnGroups (TestFunction IsHaarIntegral IsIntegral)

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]
  (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)
  (a : Weight N p) (b : Weight N q)
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))

theorem continuous_Gfun (l : HCParam (sgn p q)) {τ : maxCompactU (sgn p q) → Matrix (Pair JA JB) (Pair JA JB) ℂ}
    (hτ : IsKRep τ) (w ℓ : Pair JA JB → ℂ) : Continuous (Gfun l τ w ℓ) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_Gvec l w ℓ hτ (Pi.single j 1))

include hp hq in
/-- **The reproducing formula for the kernel `F₀`.** -/
theorem reproduce_F₀ (hcore : Core) (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.reproducingGap N p q) a b)
    (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A)
    (hAw : HasHighestWeight A hA a) (hBi : IsIrreducible N B) (hBw : HasHighestWeight B hB b)
    (w ℓ : Pair JA JB → ℂ) (hcoef : IsCoef (lpar hp hq a b) (tau hp hq A B) w ℓ)
    {H : TestFunction N (unitaryPQ N p q) → N.R} (hH : IsHaarIntegral H) :
    ∃ c : N.C, ∀ f : Elem (unitaryPQ N p q) → Pair JA JB → N.C, IsSolution hG hc hR a b A B f →
      ∀ (x : Elem (unitaryPQ N p q)) (i : Pair JA JB) (u : Elem (unitaryPQ N p q) → N.C),
        (∀ y z : Elem (unitaryPQ N p q), product y.val z.val = x.val →
          u y = apply (ofFm (F₀m hp hq A B a b w ℓ) z) (f y) i) →
        IsIntegral H u (Arithmetic.mul c (f x i)) := by
  classical
  have hτ := isKRep_tau hp hq A B hA hB ha hb hAi hAw hBi hBw
  have hgl := hasLargeGap hp hq a b ha hb hgap
  have := nonempty_idx (N := N) hp hq
  obtain ⟨a', -, -, hbr⟩ := TheoryLayer.Proofs.FunctionsOnGroups.exists_isIntegral_iff hG hc hH
  obtain ⟨β, -, hβ⟩ := exists_haar_transport hG hc
  set l := lpar hp hq a b
  set τ := tau hp hq A B
  set sv := sval l (Pair JA JB)
  set d := (-l).formalDegree
  set K₀ : ℂ := (β : ℂ) * (sv⁻¹ * (((d : ℂ)⁻¹ * ((ℓ ⬝ᵥ w) / Fintype.card (Pair JA JB)))))
  refine ⟨(TheoryLayer.Proofs.Representations.complexEquiv N).symm ((a' : ℂ) * K₀), fun f hf x i u hu => ?_⟩
  have hgood := isGood_Ftr hp hq A B hcore a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR w ℓ hcoef f hf
  set x' := toUS x
  obtain ⟨hint, hval⟩ := integral_Gvec (w := w) hgl hτ hgood x'
  set φ : USign (sgn p q) → ℂ := fun y' => sv⁻¹ * (Gvec l τ w ℓ (y'⁻¹ * x') (Ftr f y')) i with hφdef
  have hinti : Integrable (fun y' : USign (sgn p q) => (Gvec l τ w ℓ (y'⁻¹ * x') (Ftr f y')) i) volume :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Pair JA JB => ℂ) i).integrable_comp hint
  have hφi : Integrable φ volume := hinti.const_mul _
  have hφint : ∫ y', φ y' = sv⁻¹ * ((((d : ℂ)⁻¹ * ((ℓ ⬝ᵥ w) / Fintype.card (Pair JA JB))) • Ftr f x') i) := by
    rw [hφdef, integral_const_mul, ← integral_apply' hint i, hval]
  have hφc : Continuous φ := by
    have h1 : Continuous fun y' : USign (sgn p q) => Gfun l τ w ℓ (y'⁻¹ * x') *ᵥ Ftr f y' :=
      ((continuous_Gfun l hτ w ℓ).comp (continuous_inv.mul continuous_const)).matrix_mulVec
        hgood.continuous
    have h2 : (fun y' : USign (sgn p q) => Gfun l τ w ℓ (y'⁻¹ * x') *ᵥ Ftr f y') =
        fun y' => Gvec l τ w ℓ (y'⁻¹ * x') (Ftr f y') := funext fun y' => Gfun_mulVec l w ℓ hτ _ _
    rw [h2] at h1
    exact continuous_const.mul ((continuous_apply i).comp h1)
  have hu' : ∀ g : Grp hG hc, TheoryLayer.Proofs.Topology2.complexMap N.R (u g) = φ (L2.grpEquiv hG hc g) := by
    intro g
    set z : Elem (unitaryPQ N p q) := ofUS' ((toUS (g : Elem (unitaryPQ N p q)))⁻¹ * x')
    have hz : product (g : Elem (unitaryPQ N p q)).val z.val = x.val := by
      apply toMatrix_injective N
      rw [toMatrix_product, toMatrix_ofUS']
      have h3 : (toUS (g : Elem (unitaryPQ N p q)) * ((toUS (g : Elem (unitaryPQ N p q)))⁻¹ * x') :
          USign (sgn p q)) = x' := by group
      have h2 := congrArg (fun v : USign (sgn p q) => v.1.1) h3
      exact h2
    rw [hu g z hz]
    show complexHom N (apply (ofFm (F₀m hp hq A B a b w ℓ) z) (f g) i) = φ (toUS (g : Elem (unitaryPQ N p q)))
    rw [Construction.complexHom_apply]
    have e1 : (Matrix.of fun x₁ y₁ => complexHom N (ofFm (F₀m hp hq A B a b w ℓ) z x₁ y₁)) =
        F₀m hp hq A B a b w ℓ (toUS z) := by
      ext x₁ y₁; exact complexHom_ofFm _ z x₁ y₁
    rw [e1, toUS_ofUS']
    have e2 : (fun y => complexHom N (f g y)) = Ftr f (toUS (g : Elem (unitaryPQ N p q))) :=
      (Ftr_toUS f g).symm
    rw [e2]
    show ((sv⁻¹ • Gfun l τ w ℓ _) *ᵥ Ftr f (toUS (g : Elem (unitaryPQ N p q)))) i = _
    rw [smul_mulVec, Gfun_mulVec l w ℓ hτ]
    rfl
  have hint_u : Integrable (fun g : Grp hG hc => TheoryLayer.Proofs.Topology2.complexMap N.R (u g))
      (haarG hG hc) := by
    rw [funext hu']; exact ((hβ φ).1).1 hφi
  have hcont_u : Continuous fun g : Grp hG hc => TheoryLayer.Proofs.Topology2.complexMap N.R (u g) := by
    rw [funext hu']; exact hφc.comp (L2.grpEquiv hG hc).continuous
  rw [hbr u hint_u hcont_u, funext hu', (hβ φ).2, hφint]
  have e3 : Ftr f x' i = complexHom N (f x i) := by rw [Ftr_toUS]
  rw [Pi.smul_apply, smul_eq_mul, e3]
  show complexHom N (Arithmetic.mul ((TheoryLayer.Proofs.Representations.complexEquiv N).symm ((a' : ℂ) * K₀))
    (f x i)) = _
  rw [TheoryLayer.Proofs.LieAlgebra.complexHom_mul, TheoryLayer.Proofs.LieAlgebra.complexHom_symm,
    Complex.real_smul]
  simp only [K₀]
  ring

end Reproducing

/-! ## The claims -/

/-- **The claim `KernelExists`**: for the gap `2000 n³`, there is a kernel. -/
theorem kernelExists [TheoryLayer.DiscreteSeries.Claims1] : TheoryLayer.Proofs.DiscreteSeries.Old.KernelExists := by
  intro N p q _ _ _ hp hq a b ha hb hgap JA JB _ _ A B hA hB hAi hAw hBi hBw hG hc hR
  exact exists_isKernel hp hq A B a b hG hc hR ha hb hgap hA hB hAi hAw hBi hBw

/-- **The conjecture `KernelExistsUnique`, given `Core`**: for the gap `2000 n³`, there is exactly one kernel. -/
theorem kernelExistsUnique_of_core (hcore : Core) [TheoryLayer.DiscreteSeries.Claims1] :
    TheoryLayer.Proofs.DiscreteSeries.Old.KernelExistsUnique := by
  intro N p q _ _ _ hp hq a b ha hb hgap JA JB _ _ A B hA hB hAi hAw hBi hBw hG hc hR
  obtain ⟨F, hF⟩ := exists_isKernel hp hq A B a b hG hc hR ha hb hgap hA hB hAi hAw hBi hBw
  exact ⟨F, hF, fun F' hF' => isKernel_unique hp hq A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR hcore hF' hF⟩

/-- **The conjecture `ReproducingFormula`, given `Core`**: for the gap `2000 n³`, every solution is reproduced by the
kernel. -/
theorem reproducingFormula_of_core (hcore : Core) [TheoryLayer.DiscreteSeries.Claims1] :
    TheoryLayer.Proofs.DiscreteSeries.Old.ReproducingFormula := by
  intro N p q _ _ _ hp hq a b ha hb hgap JA JB _ _ A B hA hB hAi hAw hBi hBw hG hc hR F H hF hH
  obtain ⟨w, ℓ, hcoef⟩ := exists_coef hp hq A B hA hB ha hb hAi hAw hBi hBw (lpar hp hq a b)
    (lowestKType_eq hp hq a b ha hb hgap)
  have hF₀ := isKernel_F₀ hp hq A B a b hG hc hR ha hb hgap hA hB hAi hAw hBi hBw w ℓ hcoef
  have e := isKernel_unique hp hq A B a b ha hb hgap hA hB hAi hAw hBi hBw hG hc hR hcore hF hF₀
  subst e
  exact reproduce_F₀ hp hq A B a b hG hc hR hcore ha hb hgap hA hB hAi hAw hBi hBw w ℓ hcoef hH

end TheoryLayer.Proofs.DiscreteSeries.Kernel
