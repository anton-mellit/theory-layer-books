import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Construction

/-!
# Infinitesimal covariance: right derivatives of a covariant function along `K`

Untrusted proof code. Let `f : U(p,q) → A ⊗ B` be covariant in the sense of the book
`TheoryLayer.Drafts.DiscreteSeries`: `(A(k_p) ⊗ B(k_q)) f(g k) = f(g)` for `k = diag(k_p, k_q)` in `K = U(p) × U(q)`,
where `A`, `B` are representations of `U(p)`, `U(q)`. Write `dA`, `dB` for the complexified derivatives of `A`, `B`
(`dC (repMatrix A)`, `dC (repMatrix B)` of `TheoryLayer.Proofs.LieAlgebra`), and `P ⊗ Q` for the tensor product of
matrices acting on vectors indexed by pairs (`kronC` of `Glue.lean`, the book's `kron` over Mathlib's complex
numbers).

* **Real directions** (`rightDerivative_blockDiag`). Let `X = diag(X_p, X_q)` be block diagonal in the Lie algebra of
  `U(p,q)`; then `X_p`, `X_q` are skew-Hermitian, `exp(t X) = diag(exp(t X_p), exp(t X_q))` lies in `K`, and
  `A(exp(t X_p)) = exp(t dA(X_p))`. So `(exp(t dA(X_p)) ⊗ exp(t dB(X_q))) f(g exp(t X)) = f(g)` for all `t`, and the
  derivative at `t = 0` gives `R_X f(g) = −(dA(X_p) ⊗ 1 + 1 ⊗ dB(X_q)) f(g)`.
* **Complex directions** (`complexRightDerivative_blockDiag`, `complexRightDerivative_of_blocks`). For a block
  diagonal complex matrix `Z = diag(Z_p, Z_q)`, the complexified right derivative of the book is
  `R_Z f(g) = −(dA(Z_p) ⊗ 1 + 1 ⊗ dB(Z_q)) f(g)`: if `Z = X + i Y` with `X`, `Y` in the Lie algebra of `U(p,q)`, then
  `X` and `Y` are block diagonal, and `dA(Z_p) = dA(X_p) + i dA(Y_p)`.
* **Elementary matrices** (`complexRightDerivative_elementary_upper`, `complexRightDerivative_elementary_lower`):
  `R_{E_rs} f(g) = −(dA(E_ij) ⊗ 1) f(g)` for `r = i`, `s = j` in the first block, and
  `R_{E_rs} f(g) = −(1 ⊗ dB(E_jl)) f(g)` for `r = p + j`, `s = p + l` in the second block.

No smoothness is needed: the statements are about any function `D` which is a (complexified) right derivative of
`f` in the sense of the book. The entries of `P ⊗ 1` and `1 ⊗ Q` applied to a vector are written out in
`kronC_one_right_mulVec` and `kronC_one_left_mulVec`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Infinitesimal

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.LieAlgebra (lieAlgebra add smul imag)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn elementary)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ maxCompact IsUpperBlock IsLowerBlock kron IsCovariant)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove IsRightDerivative IsComplexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective toMatrix toMatrix_apply toMatrix_injective
  toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (expCurve expCurve_zero expCurve_add expCurve_mul_neg hasDerivAt_expCurve_zero
  hasDerivAt_matrix_iff eq_expCurve exp_eq_expCurve repMatrix repMatrix_toU toU toMatrix_toU IsContRep unitarySet
  isContRep_repMatrix IsSkew expCurve_mem dRep dC dC_eq dCLin rep_expCurve toMatrix_add toMatrix_smul complexHom_add
  complexHom_mul complexHom_imag)
open TheoryLayer.Proofs.FunctionsOnGroups (IsRightDerivative.hasDerivAt)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open Matrix
open scoped Matrix.Norms.Operator

set_option linter.unusedSectionVars false

/-! ## Mathlib: the exponential of a block diagonal matrix -/

section Blocks

variable {n α β : Type} [Fintype n] [Fintype α] [Fintype β] [DecidableEq n] [DecidableEq α] [DecidableEq β]
  (e : α ⊕ β ≃ n)

/-- **The exponential of a block diagonal matrix** is block diagonal, with the exponentials of the blocks. -/
theorem expCurve_blockDiag {X : Matrix n n ℂ} (hX : IsBlockDiag e X) (t : ℝ) :
    IsBlockDiag e (expCurve X t) ∧ blk₁ e (expCurve X t) = expCurve (blk₁ e X) t ∧
      blk₂ e (expCurve X t) = expCurve (blk₂ e X) t := by
  let c : ℝ → Matrix n n ℂ := fun t =>
    (fromBlocks (expCurve (blk₁ e X) t) 0 0 (expCurve (blk₂ e X) t)).submatrix e.symm e.symm
  have h0 : c 0 = 1 := by
    simp only [c, expCurve_zero, fromBlocks_one, submatrix_one_equiv]
  have hadd : ∀ s t, c (s + t) = c s * c t := by
    intro s t
    simp only [c, expCurve_add, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
  have hd : HasDerivAt c X 0 := by
    have h1 := fun a a' => hasDerivAt_pi.1 (hasDerivAt_pi.1
      ((hasDerivAt_matrix_iff _ _ _).1 (hasDerivAt_expCurve_zero (blk₁ e X))) a) a'
    have h2 := fun b b' => hasDerivAt_pi.1 (hasDerivAt_pi.1
      ((hasDerivAt_matrix_iff _ _ _).1 (hasDerivAt_expCurve_zero (blk₂ e X))) b) b'
    refine (hasDerivAt_matrix_iff _ _ _).2 (hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => ?_)
    obtain ⟨x, rfl⟩ := e.surjective r
    obtain ⟨y, rfl⟩ := e.surjective s
    rcases x with a | b <;> rcases y with a' | b'
    · simpa [c, blk₁] using h1 a a'
    · simpa [c, (hX a b').1] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [c, (hX a' b).2] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [c, blk₂] using h2 b b'
  have hct : expCurve X t = c t := (congrFun (eq_expCurve h0 hadd hd) t).symm
  rw [hct]
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · simp [c]
  · ext a a'
    simp [c, blk₁]
  · ext b b'
    simp [c, blk₂]

end Blocks

/-! ## Mathlib: tensor products of matrices -/

section Kron

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype (Pair A B)]
  [DecidableEq (Pair A B)]

theorem kronC_add_left (M M' : Matrix A A ℂ) (L : Matrix B B ℂ) : kronC (M + M') L = kronC M L + kronC M' L := by
  ext x y
  simp only [kronC, Matrix.add_apply]
  ring

theorem kronC_add_right (M : Matrix A A ℂ) (L L' : Matrix B B ℂ) : kronC M (L + L') = kronC M L + kronC M L' := by
  ext x y
  simp only [kronC, Matrix.add_apply]
  ring

theorem kronC_smul_left (c : ℂ) (M : Matrix A A ℂ) (L : Matrix B B ℂ) : kronC (c • M) L = c • kronC M L := by
  ext x y
  simp only [kronC, Matrix.smul_apply, smul_eq_mul]
  ring

theorem kronC_smul_right (c : ℂ) (M : Matrix A A ℂ) (L : Matrix B B ℂ) : kronC M (c • L) = c • kronC M L := by
  ext x y
  simp only [kronC, Matrix.smul_apply, smul_eq_mul]
  ring

theorem kronC_zero_right (M : Matrix A A ℂ) : kronC M (0 : Matrix B B ℂ) = 0 := by
  ext x y
  simp [kronC]

theorem kronC_zero_left (L : Matrix B B ℂ) : kronC (0 : Matrix A A ℂ) L = 0 := by
  ext x y
  simp [kronC]

/-- **`(M ⊗ 1) v`**, entry by entry: `Σ_a M(x₁, a) v(a, x₂)`. -/
theorem kronC_one_right_mulVec (M : Matrix A A ℂ) (v : Pair A B → ℂ) (x : Pair A B) :
    (kronC M (1 : Matrix B B ℂ) *ᵥ v) x = ∑ a, M x.fst a * v ⟨a, x.snd⟩ := by
  simp only [mulVec, dotProduct, kronC, sum_pair]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single x.snd]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`(1 ⊗ L) v`**, entry by entry: `Σ_b L(x₂, b) v(x₁, b)`. -/
theorem kronC_one_left_mulVec (L : Matrix B B ℂ) (v : Pair A B → ℂ) (x : Pair A B) :
    (kronC (1 : Matrix A A ℂ) L *ᵥ v) x = ∑ b, L x.snd b * v ⟨x.fst, b⟩ := by
  simp only [mulVec, dotProduct, kronC, sum_pair]
  rw [Finset.sum_eq_single x.fst]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem expCurve_neg_mul (D : Matrix A A ℂ) (s : ℝ) : expCurve (-D) s * expCurve D s = 1 := by
  have := expCurve_mul_neg (-D) s
  rwa [neg_neg] at this

/-- **The derivative of a covariant curve.** If `(exp(s P) ⊗ exp(s Q)) v(s) = w` for every real `s`, then every
coordinate of `v` has the derivative `−(P ⊗ 1 + 1 ⊗ Q) w` at `s = 0`. -/
theorem hasDerivAt_of_kron_exp (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (v : ℝ → Pair A B → ℂ) (w : Pair A B → ℂ)
    (h : ∀ s, kronC (expCurve P s) (expCurve Q s) *ᵥ v s = w) (x : Pair A B) :
    HasDerivAt (fun s => v s x) (-((kronC P 1 + kronC 1 Q) *ᵥ w) x) 0 := by
  have hv : ∀ s, v s = kronC (expCurve (-P) s) (expCurve (-Q) s) *ᵥ w := by
    intro s
    rw [← h s, Matrix.mulVec_mulVec, kronC_mul, expCurve_neg_mul, expCurve_neg_mul, kronC_one, Matrix.one_mulVec]
  have hP : ∀ a a', HasDerivAt (fun s => expCurve (-P) s a a') ((-P) a a') 0 := fun a a' =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 ((hasDerivAt_matrix_iff _ _ _).1 (hasDerivAt_expCurve_zero (-P))) a) a'
  have hQ : ∀ b b', HasDerivAt (fun s => expCurve (-Q) s b b') ((-Q) b b') 0 := fun b b' =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 ((hasDerivAt_matrix_iff _ _ _).1 (hasDerivAt_expCurve_zero (-Q))) b) b'
  have e : (fun s => v s x) =
      fun s => ∑ y, expCurve (-P) s x.fst y.fst * expCurve (-Q) s x.snd y.snd * w y := by
    funext s
    rw [hv s]
    rfl
  rw [e]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    ((hP x.fst y.fst).mul (hQ x.snd y.snd)).mul_const (w y)
  convert hsum using 1
  simp only [expCurve_zero, mulVec, dotProduct, kronC, Matrix.add_apply, Matrix.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end Kron

/-! ## The book: block diagonal matrices in the Lie algebra of `U(p,q)` -/

section Book

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)

/-- The entries of `X* J + J X`. -/
theorem lie_apply {X : Matrix (Idx N p q) (Idx N p q) ℂ}
    (h : star X * signM N p q + signM N p q * X = 0) (r s : Idx N p q) :
    star (X s r) * ((sgn p q s : ℤ) : ℂ) + ((sgn p q r : ℤ) : ℂ) * X r s = 0 := by
  rw [← signMatrix_sgn] at h
  have h1 := congrFun (congrFun h r) s
  simpa [_root_.signMatrix, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply]
    using h1

/-- **The blocks of a matrix of the Lie algebra of `U(p,q)` are skew-Hermitian.** -/
theorem isSkew_blk {X : Matrix (Idx N p q) (Idx N p q) ℂ} (h : star X * signM N p q + signM N p q * X = 0) :
    IsSkew (blk₁ (emb hp hq) X) ∧ IsSkew (blk₂ (emb hp hq) X) := by
  constructor
  · ext a a'
    have h1 := lie_apply h (emb hp hq (Sum.inl a)) (emb hp hq (Sum.inl a'))
    rw [sgn_inl, sgn_inl] at h1
    simp only [Units.val_one, Int.cast_one, mul_one, one_mul] at h1
    simp only [blk₁, Matrix.star_apply, Matrix.neg_apply, Matrix.submatrix_apply]
    exact eq_neg_of_add_eq_zero_left h1
  · ext b b'
    have h1 := lie_apply h (emb hp hq (Sum.inr b)) (emb hp hq (Sum.inr b'))
    rw [sgn_inr, sgn_inr] at h1
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_mul, one_mul] at h1
    simp only [blk₂, Matrix.star_apply, Matrix.neg_apply, Matrix.submatrix_apply]
    linear_combination -h1

/-- **The parts of a block diagonal matrix are block diagonal**: if `X`, `Y` are in the Lie algebra of `U(p,q)` and
`X + i Y` is block diagonal, then `X` and `Y` are block diagonal. -/
theorem isBlockDiag_parts {X Y : Matrix (Idx N p q) (Idx N p q) ℂ}
    (hX : star X * signM N p q + signM N p q * X = 0) (hY : star Y * signM N p q + signM N p q * Y = 0)
    (h : IsBlockDiag (emb hp hq) (X + Complex.I • Y)) : IsBlockDiag (emb hp hq) X ∧ IsBlockDiag (emb hp hq) Y := by
  have key : ∀ a b, X (emb hp hq (Sum.inl a)) (emb hp hq (Sum.inr b)) = 0 ∧
      X (emb hp hq (Sum.inr b)) (emb hp hq (Sum.inl a)) = 0 ∧
      Y (emb hp hq (Sum.inl a)) (emb hp hq (Sum.inr b)) = 0 ∧
      Y (emb hp hq (Sum.inr b)) (emb hp hq (Sum.inl a)) = 0 := by
    intro a b
    set r := emb hp hq (Sum.inl a)
    set s := emb hp hq (Sum.inr b)
    have h1 := lie_apply hX r s
    have h2 := lie_apply hY r s
    rw [sgn_inl, sgn_inr] at h1 h2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one, one_mul] at h1 h2
    have h3 : X r s + Complex.I * Y r s = 0 := by simpa using (h a b).1
    have h4 : X s r + Complex.I * Y s r = 0 := by simpa using (h a b).2
    have h5 : star (X s r) - Complex.I * star (Y s r) = 0 := by
      have := congrArg star h4
      simpa [sub_eq_add_neg] using this
    have hXrs : X r s = 0 := by
      have e1 : X r s = star (X s r) := by linear_combination h1
      have e2 : Y r s = star (Y s r) := by linear_combination h2
      rw [← e1, ← e2] at h5
      linear_combination (1 / 2 : ℂ) * h3 + (1 / 2 : ℂ) * h5
    have hYrs : Y r s = 0 := by
      rw [hXrs, zero_add] at h3
      exact (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
    have hXsr : X s r = 0 := by
      rw [hXrs] at h1
      have : star (X s r) = 0 := by linear_combination -h1
      simpa using this
    have hYsr : Y s r = 0 := by
      rw [hXsr, zero_add] at h4
      exact (mul_eq_zero.1 h4).resolve_left Complex.I_ne_zero
    exact ⟨hXrs, hXsr, hYrs, hYsr⟩
  exact ⟨fun a b => ⟨(key a b).1, (key a b).2.1⟩, fun a b => ⟨(key a b).2.2.1, (key a b).2.2.2⟩⟩

/-- The entries of a block diagonal matrix between the two blocks vanish. -/
theorem apply_eq_zero_of_isBlockDiag {M : Matrix (Idx N p q) (Idx N p q) ℂ} (hM : IsBlockDiag (emb hp hq) M)
    {r s : Idx N p q} (h : sgn p q r ≠ sgn p q s) : M r s = 0 := by
  obtain ⟨x, rfl⟩ := (emb hp hq).surjective r
  obtain ⟨y, rfl⟩ := (emb hp hq).surjective s
  rcases x with a | b <;> rcases y with a' | b'
  · exact absurd (by rw [sgn_inl, sgn_inl]) h
  · exact (hM a b').1
  · exact (hM a' b).2
  · exact absurd (by rw [sgn_inr, sgn_inr]) h

/-- A matrix of the book whose entries between the two blocks vanish is block diagonal. -/
theorem isBlockDiag_of_offBlock {Z : Idx N p q → Idx N p q → N.C}
    (hoff : ∀ r s : Idx N p q, (r.val ≤ p ∧ ¬ s.val ≤ p) ∨ (¬ r.val ≤ p ∧ s.val ≤ p) → Z r s = 0) :
    IsBlockDiag (emb hp hq) (toMatrix N Z) := by
  intro a b
  have hne : sgn p q (emb hp hq (Sum.inl a)) ≠ sgn p q (emb hp hq (Sum.inr b)) := by
    rw [sgn_inl, sgn_inr]
    decide
  constructor
  · rw [toMatrix_apply, hoff _ _ ((sgn_ne_iff _ _).1 hne)]
    exact map_zero (complexHom N)
  · rw [toMatrix_apply, hoff _ _ ((sgn_ne_iff _ _).1 hne.symm)]
    exact map_zero (complexHom N)

/-! ## Infinitesimal covariance -/

variable {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → JA → JA → N.C)
  (B : Un N q → JB → JB → N.C) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B)
  (hG : IsMatrixGroup (unitaryPQ N p q)) {f : Elem (unitaryPQ N p q) → Pair JA JB → N.C}

include hA hB in
/-- **Infinitesimal covariance, real directions.** For a covariant `f` and a block diagonal matrix
`X = diag(X_p, X_q)` of the Lie algebra of `U(p,q)`, the right derivative `F = R_X f` is
`F(g) = −(dA(X_p) ⊗ 1 + 1 ⊗ dB(X_q)) f(g)`. -/
theorem rightDerivative_blockDiag (hcov : IsCovariant A B f) {X : Idx N p q → Idx N p q → N.C}
    {hX : lieAlgebra (unitaryPQ N p q) X} (hbd : IsBlockDiag (emb hp hq) (toMatrix N X))
    {F : Elem (unitaryPQ N p q) → Pair JA JB → N.C} (hF : IsRightDerivative hG f X hX F)
    (g : Elem (unitaryPQ N p q)) :
    (fun x => complexHom N (F g x)) =
      -((kronC (dRep (repMatrix A) (blk₁ (emb hp hq) (toMatrix N X))) 1 +
          kronC 1 (dRep (repMatrix B) (blk₂ (emb hp hq) (toMatrix N X)))) *ᵥ fun y => complexHom N (f g y)) := by
  funext x
  have hlie : star (toMatrix N X) * signM N p q + signM N p q * toMatrix N X = 0 :=
    (lieAlgebra_unitaryPQ_iff X).1 hX
  obtain ⟨hs₁, hs₂⟩ := isSkew_blk hp hq hlie
  have hπA := isContRep_repMatrix A hA
  have hπB := isContRep_repMatrix B hB
  refine HasDerivAt.unique (IsRightDerivative.hasDerivAt hG hF g x) ?_
  rw [Pi.neg_apply]
  refine hasDerivAt_of_kron_exp _ _
    (fun s y => complexHom N (f (rightMove hG g X hX ((realEquiv N.R).symm s)) y)) _ (fun s => ?_) x
  obtain ⟨hbd0, hbd1, hbd2⟩ := expCurve_blockDiag (emb hp hq) hbd s
  have hexp : toMatrix N (TheoryLayer.LieAlgebra.exp X ((realEquiv N.R).symm s)) = expCurve (toMatrix N X) s := by
    rw [exp_eq_expCurve, OrderRingIso.apply_symm_apply]
  let k : Elem (maxCompact N p q) := ⟨TheoryLayer.LieAlgebra.exp X ((realEquiv N.R).symm s),
    hX _, fun r s' h => by
      apply complexHom_injective N
      have h1 : complexHom N (TheoryLayer.LieAlgebra.exp X ((realEquiv N.R).symm s) r s') =
          expCurve (toMatrix N X) s r s' := congrFun (congrFun hexp r) s'
      rw [h1, apply_eq_zero_of_isBlockDiag hp hq hbd0 ((sgn_ne_iff r s').2 h)]
      exact (map_zero (complexHom N)).symm⟩
  have hm₁ : expCurve (blk₁ (emb hp hq) (toMatrix N X)) s ∈ unitarySet (Index N p) := expCurve_mem hs₁ s
  have hm₂ : expCurve (blk₂ (emb hp hq) (toMatrix N X)) s ∈ unitarySet (Index N q) := expCurve_mem hs₂ s
  have hup : IsUpperBlock k.val (toU N hm₁).val := by
    intro i i' r r' hr hr'
    have e1 : r = emb hp hq (Sum.inl i) := Elem.ext' hr
    have e2 : r' = emb hp hq (Sum.inl i') := Elem.ext' hr'
    subst e1 e2
    apply complexHom_injective N
    have h1 : complexHom N ((toU N hm₁).val i i') = expCurve (blk₁ (emb hp hq) (toMatrix N X)) s i i' :=
      congrFun (congrFun (toMatrix_toU (N := N) hm₁) i) i'
    have h2 : complexHom N (k.val (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl i'))) =
        expCurve (toMatrix N X) s (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl i')) :=
      congrFun (congrFun hexp _) _
    rw [h1, h2, ← hbd1]
    rfl
  have hlow : IsLowerBlock k.val (toU N hm₂).val := by
    intro j j' r r' hr hr'
    have e1 : r = emb hp hq (Sum.inr j) := Elem.ext' hr
    have e2 : r' = emb hp hq (Sum.inr j') := Elem.ext' hr'
    subst e1 e2
    apply complexHom_injective N
    have h1 : complexHom N ((toU N hm₂).val j j') = expCurve (blk₂ (emb hp hq) (toMatrix N X)) s j j' :=
      congrFun (congrFun (toMatrix_toU (N := N) hm₂) j) j'
    have h2 : complexHom N (k.val (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr j'))) =
        expCurve (toMatrix N X) s (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr j')) :=
      congrFun (congrFun hexp _) _
    rw [h1, h2, ← hbd2]
    rfl
  have hc := hcov g (rightMove hG g X hX ((realEquiv N.R).symm s)) k (toU N hm₁) (toU N hm₂) rfl hup hlow
  funext y
  have hc' : complexHom N (apply (kron (A (toU N hm₁)) (B (toU N hm₂)))
      (f (rightMove hG g X hX ((realEquiv N.R).symm s))) y) = complexHom N (f g y) :=
    congrArg (fun v => complexHom N (v y)) hc
  rw [Construction.complexHom_apply, toMatrix_kron] at hc'
  have eA : (Matrix.of fun a a' => complexHom N (A (toU N hm₁) a a')) =
      expCurve (dRep (repMatrix A) (blk₁ (emb hp hq) (toMatrix N X))) s := by
    rw [← rep_expCurve hπA hs₁ s, repMatrix_toU A hm₁]
    rfl
  have eB : (Matrix.of fun b b' => complexHom N (B (toU N hm₂) b b')) =
      expCurve (dRep (repMatrix B) (blk₂ (emb hp hq) (toMatrix N X))) s := by
    rw [← rep_expCurve hπB hs₂ s, repMatrix_toU B hm₂]
    rfl
  rw [eA, eB] at hc'
  exact hc'

include hA hB in
/-- **Infinitesimal covariance, complex directions.** For a covariant `f` and a block diagonal complex matrix
`Z = diag(Z_p, Z_q)`, the complexified right derivative `D = R_Z f` of the book is
`D(g) = −(dA(Z_p) ⊗ 1 + 1 ⊗ dB(Z_q)) f(g)`. -/
theorem complexRightDerivative_blockDiag (hcov : IsCovariant A B f) {Z : Idx N p q → Idx N p q → N.C}
    (hbd : IsBlockDiag (emb hp hq) (toMatrix N Z)) {D : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hD : IsComplexRightDerivative hG f Z D) (g : Elem (unitaryPQ N p q)) :
    (fun x => complexHom N (D g x)) =
      -((kronC (dC (repMatrix A) (blk₁ (emb hp hq) (toMatrix N Z))) 1 +
          kronC 1 (dC (repMatrix B) (blk₂ (emb hp hq) (toMatrix N Z)))) *ᵥ fun y => complexHom N (f g y)) := by
  obtain ⟨X, hX, Y, hY, FX, FY, hZ, hFX, hFY, rfl⟩ := hD
  have hZm : toMatrix N Z = toMatrix N X + Complex.I • toMatrix N Y := by
    rw [hZ, toMatrix_add, toMatrix_smul, complexHom_imag]
  have hlX := (lieAlgebra_unitaryPQ_iff X).1 hX
  have hlY := (lieAlgebra_unitaryPQ_iff Y).1 hY
  rw [hZm] at hbd ⊢
  obtain ⟨hbdX, hbdY⟩ := isBlockDiag_parts hp hq hlX hlY hbd
  have eX := rightDerivative_blockDiag hp hq A B hA hB hG hcov hbdX hFX g
  have eY := rightDerivative_blockDiag hp hq A B hA hB hG hcov hbdY hFY g
  obtain ⟨sX₁, sX₂⟩ := isSkew_blk hp hq hlX
  obtain ⟨sY₁, sY₂⟩ := isSkew_blk hp hq hlY
  have e1 : blk₁ (emb hp hq) (toMatrix N X + Complex.I • toMatrix N Y) =
      blk₁ (emb hp hq) (toMatrix N X) + Complex.I • blk₁ (emb hp hq) (toMatrix N Y) := rfl
  have e2 : blk₂ (emb hp hq) (toMatrix N X + Complex.I • toMatrix N Y) =
      blk₂ (emb hp hq) (toMatrix N X) + Complex.I • blk₂ (emb hp hq) (toMatrix N Y) := rfl
  have e3 : (fun x => complexHom N (FX g x + imag N * FY g x)) =
      (fun x => complexHom N (FX g x)) + Complex.I • fun x => complexHom N (FY g x) := by
    funext x
    simp only [map_add, map_mul, complexHom_imag, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e1, e2, dC_eq sX₁ sY₁, dC_eq sX₂ sY₂, kronC_add_left, kronC_smul_left, kronC_add_right, kronC_smul_right]
  refine e3.trans ?_
  rw [eX, eY]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_neg, smul_add, neg_add]
  abel

include hp hq hA hB in
/-- **Infinitesimal covariance**, for a complex matrix `Z` of the book given by its blocks: if the entries of `Z`
between the two blocks vanish, `Z_p` is its upper left block and `Z_q` its lower right block, then
`R_Z f(g) = −(dA(Z_p) ⊗ 1 + 1 ⊗ dB(Z_q)) f(g)`. -/
theorem complexRightDerivative_of_blocks (hcov : IsCovariant A B f) {Z : Idx N p q → Idx N p q → N.C}
    {Zp : Index N p → Index N p → N.C} {Zq : Index N q → Index N q → N.C}
    (hoff : ∀ r s : Idx N p q, (r.val ≤ p ∧ ¬ s.val ≤ p) ∨ (¬ r.val ≤ p ∧ s.val ≤ p) → Z r s = 0)
    (hZp : IsUpperBlock Z Zp) (hZq : IsLowerBlock Z Zq) {D : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hD : IsComplexRightDerivative hG f Z D) (g : Elem (unitaryPQ N p q)) :
    (fun x => complexHom N (D g x)) =
      -((kronC (dC (repMatrix A) (toMatrix N Zp)) 1 + kronC 1 (dC (repMatrix B) (toMatrix N Zq))) *ᵥ
        fun y => complexHom N (f g y)) := by
  have h := complexRightDerivative_blockDiag hp hq A B hA hB hG hcov (isBlockDiag_of_offBlock hp hq hoff) hD g
  have e1 : blk₁ (emb hp hq) (toMatrix N Z) = toMatrix N Zp := by
    ext i i'
    exact congrArg (complexHom N) (hZp i i' (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl i')) rfl rfl).symm
  have e2 : blk₂ (emb hp hq) (toMatrix N Z) = toMatrix N Zq := by
    ext j j'
    exact congrArg (complexHom N) (hZq j j' (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr j')) rfl rfl).symm
  rwa [e1, e2] at h

include hp hq hA hB in
/-- **Infinitesimal covariance in the first block**: `R_{E_rs} f(g) = −(dA(E_ij) ⊗ 1) f(g)` for `r = i` and `s = j`
in the first block. -/
theorem complexRightDerivative_elementary_upper (hcov : IsCovariant A B f) (i j : Index N p) (r s : Idx N p q)
    (hr : r.val = i.val) (hs : s.val = j.val) {D : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hD : IsComplexRightDerivative hG f (elementary r s) D) (g : Elem (unitaryPQ N p q)) :
    (fun x => complexHom N (D g x)) =
      -(kronC (dC (repMatrix A) (Matrix.single i j 1)) 1 *ᵥ fun y => complexHom N (f g y)) := by
  have er : r = emb hp hq (Sum.inl i) := Elem.ext' hr
  have es : s = emb hp hq (Sum.inl j) := Elem.ext' hs
  subst er es
  have hE := TheoryLayer.Proofs.HighestWeight.toMatrix_elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl j))
  have hbd : IsBlockDiag (emb hp hq) (toMatrix N (elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl j)))) := by
    rw [hE]
    intro a b
    simp
  have h := complexRightDerivative_blockDiag hp hq A B hA hB hG hcov hbd hD g
  have e1 : blk₁ (emb hp hq) (Matrix.single (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl j)) (1 : ℂ)) =
      Matrix.single i j 1 := by
    ext a a'
    simp [blk₁, Matrix.single_apply]
  have e2 : blk₂ (emb hp hq) (Matrix.single (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inl j)) (1 : ℂ)) = 0 := by
    ext b b'
    simp [blk₂]
  have e3 : dC (repMatrix B) (0 : Matrix (Index N q) (Index N q) ℂ) = 0 :=
    map_zero (dCLin (isContRep_repMatrix B hB))
  rw [hE, e1, e2, e3, kronC_zero_right, add_zero] at h
  exact h

include hp hq hA hB in
/-- **Infinitesimal covariance in the second block**: `R_{E_rs} f(g) = −(1 ⊗ dB(E_jl)) f(g)` for `r = p + j` and
`s = p + l` in the second block. -/
theorem complexRightDerivative_elementary_lower (hcov : IsCovariant A B f) (j l : Index N q) (r s : Idx N p q)
    (hr : r.val = p + j.val) (hs : s.val = p + l.val) {D : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
    (hD : IsComplexRightDerivative hG f (elementary r s) D) (g : Elem (unitaryPQ N p q)) :
    (fun x => complexHom N (D g x)) =
      -(kronC 1 (dC (repMatrix B) (Matrix.single j l 1)) *ᵥ fun y => complexHom N (f g y)) := by
  have er : r = emb hp hq (Sum.inr j) := Elem.ext' hr
  have es : s = emb hp hq (Sum.inr l) := Elem.ext' hs
  subst er es
  have hE := TheoryLayer.Proofs.HighestWeight.toMatrix_elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l))
  have hbd : IsBlockDiag (emb hp hq) (toMatrix N (elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l)))) := by
    rw [hE]
    intro a b
    simp
  have h := complexRightDerivative_blockDiag hp hq A B hA hB hG hcov hbd hD g
  have e1 : blk₁ (emb hp hq) (Matrix.single (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l)) (1 : ℂ)) = 0 := by
    ext a a'
    simp [blk₁]
  have e2 : blk₂ (emb hp hq) (Matrix.single (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr l)) (1 : ℂ)) =
      Matrix.single j l 1 := by
    ext b b'
    simp [blk₂, Matrix.single_apply]
  have e3 : dC (repMatrix A) (0 : Matrix (Index N p) (Index N p) ℂ) = 0 :=
    map_zero (dCLin (isContRep_repMatrix A hA))
  rw [hE, e1, e2, e3, kronC_zero_left, zero_add] at h
  exact h

end Book

end TheoryLayer.Proofs.DiscreteSeries.Infinitesimal
