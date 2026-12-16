import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.RealForm
import TheoryLayer.Proofs.DiscreteSeries.Function
import TheoryLayer.Proofs.FunctionsOnGroups
import TheoryLayer.Proofs.HighestWeight
import TheoryLayer.Proofs.Representations

/-!
# From the book's `U(p,q)` to the compact edition's `U(diag ε)`

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. With `n = {1, …, p + q}`:

* `emb : Index N p ⊕ Index N q ≃ Idx N p q`: the first block `i ↦ i` and the second block `j ↦ p + j`;
* `sgn`: the signs `ε_r = 1` on the first block and `−1` on the second; `signMatrix sgn = J`;
* `toUS`: an element of the book's `U(p,q)` as an element of the compact edition's `U(diag ε)`;
* `blk₁`, `blk₂`: the two diagonal blocks of a matrix; the elements of `K` are block diagonal (`kmat_offBlock`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Glue

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.HighestWeight (Index Weight)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ maxCompact)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply toMatrix_injective)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix repMatrix repMatrix_val isContRep_repMatrix
  IsContRep unitarySet)
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat)
open Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

section Index

variable {N : NumberSystem} {p q : N.Z}

theorem mem_index {n : N.Z} (i : Index N n) : 1 ≤ i.val ∧ i.val ≤ n := i.mem

theorem mem_idx (r : Idx N p q) : 1 ≤ r.val ∧ r.val ≤ p + q := r.mem

/-- The first block: `i ↦ i`. -/
def ι₁ (hq : 0 < q) (i : Index N p) : Idx N p q :=
  ⟨i.val, ⟨(mem_index i).1, (mem_index i).2.trans (le_add_of_nonneg_right hq.le)⟩⟩

/-- The second block: `j ↦ p + j`. -/
def ι₂ (hp : 0 < p) (j : Index N q) : Idx N p q :=
  ⟨p + j.val, show 1 ≤ p + j.val ∧ p + j.val ≤ p + q from
    ⟨((mem_index j).1).trans (le_add_of_nonneg_left hp.le), add_le_add_right (mem_index j).2 p⟩⟩

open Classical in
/-- **The two blocks**: `{1, …, p + q} ≃ {1, …, p} ⊕ {1, …, q}`. -/
def emb (hp : 0 < p) (hq : 0 < q) : Index N p ⊕ Index N q ≃ Idx N p q where
  toFun := Sum.elim (ι₁ hq) (ι₂ hp)
  invFun r := if h : r.val ≤ p then Sum.inl ⟨r.val, ⟨(mem_index r).1, h⟩⟩
    else Sum.inr ⟨r.val - p, ⟨one_le_of_pos _ (sub_pos.2 (not_le.1 h)),
      by have := (mem_idx r).2; show r.val - p ≤ q; linarith⟩⟩
  left_inv x := by
    rcases x with i | j
    · have h : (ι₁ hq i : Idx N p q).val ≤ p := (mem_index i).2
      dsimp only
      split_ifs with h'
      · exact congrArg Sum.inl (Elem.ext' rfl)
      · exact absurd h h'
    · have h : ¬ (ι₂ hp j : Idx N p q).val ≤ p := by
        show ¬ p + j.val ≤ p
        have := (mem_index j).1
        intro h'; linarith
      dsimp only
      split_ifs with h'
      · exact absurd h' h
      · exact congrArg Sum.inr (Elem.ext' (by show p + j.val - p = j.val; ring))
  right_inv r := by
    by_cases h : r.val ≤ p
    · dsimp only
      rw [dif_pos h]
      exact Elem.ext' rfl
    · dsimp only
      rw [dif_neg h]
      exact Elem.ext' (by show p + (r.val - p) = r.val; ring)

@[simp] theorem emb_inl (hp : 0 < p) (hq : 0 < q) (i : Index N p) : (emb hp hq (Sum.inl i)).val = i.val := rfl

@[simp] theorem emb_inr (hp : 0 < p) (hq : 0 < q) (j : Index N q) : (emb hp hq (Sum.inr j)).val = p + j.val := rfl

open Classical in
/-- **The signs**: `1` on the first block, `−1` on the second. -/
def sgn (p q : N.Z) (r : Idx N p q) : ℤˣ := if r.val ≤ p then 1 else -1

theorem sgn_inl (hp : 0 < p) (hq : 0 < q) (i : Index N p) : sgn p q (emb hp hq (Sum.inl i)) = 1 :=
  if_pos (mem_index i).2

theorem sgn_inr (hp : 0 < p) (hq : 0 < q) (j : Index N q) : sgn p q (emb hp hq (Sum.inr j)) = -1 := by
  have : ¬ (emb hp hq (Sum.inr j)).val ≤ p := by
    rw [emb_inr]; have := (mem_index j).1; intro h'; linarith
  exact if_neg this

theorem sgn_eq_iff (r : Idx N p q) : sgn p q r = 1 ↔ r.val ≤ p := by
  unfold sgn; split_ifs with h <;> simp [h]

end Index


/-- A finite type of the book is a `Fintype` (a scoped instance of this namespace). -/
scoped instance (priority := low) fintypeOfFinite {A : Type} [TheoryLayer.Sets.Finite A] : Fintype A :=
  @Fintype.ofFinite A (finite_of_finite A)

/-! ## Blocks of matrices -/

section Blocks

variable {n α β : Type} [Fintype n] [Fintype α] [Fintype β] [DecidableEq n] [DecidableEq α] [DecidableEq β]
  (e : α ⊕ β ≃ n)

/-- The first diagonal block. -/
def blk₁ (M : Matrix n n ℂ) : Matrix α α ℂ := M.submatrix (fun a => e (Sum.inl a)) (fun a => e (Sum.inl a))

/-- The second diagonal block. -/
def blk₂ (M : Matrix n n ℂ) : Matrix β β ℂ := M.submatrix (fun b => e (Sum.inr b)) (fun b => e (Sum.inr b))

/-- `M` is block diagonal. -/
def IsBlockDiag (M : Matrix n n ℂ) : Prop :=
  ∀ a b, M (e (Sum.inl a)) (e (Sum.inr b)) = 0 ∧ M (e (Sum.inr b)) (e (Sum.inl a)) = 0

theorem submatrix_eq {M : Matrix n n ℂ} (hM : IsBlockDiag e M) :
    M.submatrix e e = fromBlocks (blk₁ e M) 0 0 (blk₂ e M) := by
  ext (a | b) (a' | b') <;> simp [blk₁, blk₂, (hM _ _).1, (hM _ _).2]

theorem blk_mul {M M' : Matrix n n ℂ} (hM : IsBlockDiag e M) (hM' : IsBlockDiag e M') :
    blk₁ e (M * M') = blk₁ e M * blk₁ e M' ∧ blk₂ e (M * M') = blk₂ e M * blk₂ e M' := by
  have h := congrArg (fun X => X) (submatrix_mul_equiv M M' e e e)
  rw [submatrix_eq e hM, submatrix_eq e hM', fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h
  have h2 : (M * M').submatrix e e = fromBlocks (blk₁ e (M * M')) (((M * M').submatrix e e).toBlocks₁₂)
      (((M * M').submatrix e e).toBlocks₂₁) (blk₂ e (M * M')) := by
    rw [← fromBlocks_toBlocks ((M * M').submatrix e e)]; rfl
  rw [h2] at h
  obtain ⟨h1, -, -, h4⟩ := fromBlocks_inj.1 h
  exact ⟨h1.symm, h4.symm⟩

theorem blk_star (M : Matrix n n ℂ) :
    blk₁ e (star M) = star (blk₁ e M) ∧ blk₂ e (star M) = star (blk₂ e M) := by
  constructor <;> (ext; simp [blk₁, blk₂, Matrix.star_apply])

theorem isBlockDiag_star {M : Matrix n n ℂ} (hM : IsBlockDiag e M) : IsBlockDiag e (star M) := fun a b => by
  simp [Matrix.star_apply, (hM a b).1, (hM a b).2]

theorem blk_one : blk₁ e (1 : Matrix n n ℂ) = 1 ∧ blk₂ e (1 : Matrix n n ℂ) = 1 := by
  constructor <;> (ext; simp [blk₁, blk₂])

theorem isBlockDiag_one : IsBlockDiag e (1 : Matrix n n ℂ) := fun a b => by simp [Matrix.one_apply]

theorem isBlockDiag_mul {M M' : Matrix n n ℂ} (hM : IsBlockDiag e M) (hM' : IsBlockDiag e M') :
    IsBlockDiag e (M * M') := fun a b => by
  have h := submatrix_mul_equiv M M' e e e
  rw [submatrix_eq e hM, submatrix_eq e hM', fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at h
  constructor
  · have := congrFun (congrFun h (Sum.inl a)) (Sum.inr b)
    simpa using this.symm
  · have := congrFun (congrFun h (Sum.inr b)) (Sum.inl a)
    simpa using this.symm

theorem blk_unitary {M : Matrix n n ℂ} (hM : IsBlockDiag e M) (hu : star M * M = 1) :
    star (blk₁ e M) * blk₁ e M = 1 ∧ star (blk₂ e M) * blk₂ e M = 1 := by
  have h1 := blk_mul e (isBlockDiag_star e hM) hM
  rw [hu, (blk_star e M).1, (blk_star e M).2] at h1
  exact ⟨h1.1.symm.trans (blk_one e).1, h1.2.symm.trans (blk_one e).2⟩

end Blocks


/-! ## Tensor products of matrices -/

section Kron

variable {A A' B B' : Type}

/-- The tensor product of two matrices of Mathlib, indexed by the book's pairs. -/
def kronC (M : Matrix A A' ℂ) (M' : Matrix B B' ℂ) : Matrix (Pair A B) (Pair A' B') ℂ :=
  fun x y => M x.fst y.fst * M' x.snd y.snd

theorem kronC_eq (M : Matrix A A' ℂ) (M' : Matrix B B' ℂ) :
    kronC M M' = (M ⊗ₖ M').submatrix (TheoryLayer.Proofs.Sets.pairEquiv A B)
      (TheoryLayer.Proofs.Sets.pairEquiv A' B') := rfl

theorem kronC_mul [Fintype A'] [Fintype B'] {C C' : Type} (M : Matrix A A' ℂ) (M' : Matrix B B' ℂ)
    (L : Matrix A' C ℂ) (L' : Matrix B' C' ℂ) [Fintype (Pair A' B')] :
    kronC M M' * kronC L L' = kronC (M * L) (M' * L') := by
  rw [kronC_eq, kronC_eq, kronC_eq, submatrix_mul_equiv, mul_kronecker_mul]

theorem kronC_one [DecidableEq A] [DecidableEq B] [DecidableEq (Pair A B)] :
    kronC (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 := by
  ext x y
  simp only [kronC, Matrix.one_apply]
  by_cases h1 : x.fst = y.fst <;> by_cases h2 : x.snd = y.snd
  · have : x = y := by cases x; cases y; simp_all
    simp [h1, h2, this]
  · have : x ≠ y := fun h => h2 (h ▸ rfl)
    simp [h2, this]
  · have : x ≠ y := fun h => h1 (h ▸ rfl)
    simp [h1, this]
  · have : x ≠ y := fun h => h1 (h ▸ rfl)
    simp [h1, this]

theorem sum_pair [Fintype A] [Fintype B] [Fintype (Pair A B)] (f : Pair A B → ℂ) :
    ∑ x, f x = ∑ a, ∑ b, f ⟨a, b⟩ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (TheoryLayer.Proofs.Sets.pairEquiv A B) _ _ (fun _ => rfl)

/-- The tensor product of two vectors. -/
def tensV (u : A → ℂ) (u' : B → ℂ) : Pair A B → ℂ := fun x => u x.fst * u' x.snd

theorem mulVec_tensV [Fintype A'] [Fintype B'] [Fintype (Pair A' B')]
    (M : Matrix A A' ℂ) (M' : Matrix B B' ℂ) (u : A' → ℂ) (u' : B' → ℂ) :
    kronC M M' *ᵥ tensV u u' = tensV (M *ᵥ u) (M' *ᵥ u') := by
  funext x
  simp only [mulVec, dotProduct, tensV, kronC, sum_pair]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem dot_tensV [Fintype A] [Fintype B] [Fintype (Pair A B)] (ℓ v : A → ℂ) (ℓ' v' : B → ℂ) :
    tensV ℓ ℓ' ⬝ᵥ tensV v v' = (ℓ ⬝ᵥ v) * (ℓ' ⬝ᵥ v') := by
  simp only [dotProduct, tensV, sum_pair]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem dot_kronC [Fintype A] [Fintype B] [Fintype (Pair A B)] [Fintype A'] [Fintype B'] [Fintype (Pair A' B')]
    (ℓ : A → ℂ) (ℓ' : B → ℂ) (M : Matrix A A' ℂ) (M' : Matrix B B' ℂ) (u : A' → ℂ) (u' : B' → ℂ) :
    tensV ℓ ℓ' ⬝ᵥ (kronC M M' *ᵥ tensV u u') = (ℓ ⬝ᵥ (M *ᵥ u)) * (ℓ' ⬝ᵥ (M' *ᵥ u')) := by
  rw [mulVec_tensV, dot_tensV]

theorem toMatrix_kron {N : NumberSystem} [TheoryLayer.DiscreteSeries.Claims1] (M : A → A' → N.C)
    (M' : B → B' → N.C) :
    (Matrix.of fun x y => complexHom N (TheoryLayer.DiscreteSeries.kron M M' x y)) =
      kronC (Matrix.of fun a a' => complexHom N (M a a')) (Matrix.of fun b b' => complexHom N (M' b b')) := by
  ext x y
  simp [kronC, TheoryLayer.DiscreteSeries.kron]
  exact map_mul (complexHom N) _ _

end Kron

/-! ## The group `U(p,q)` and its subgroup `K` -/

section Group

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)]

theorem signMatrix_sgn : _root_.signMatrix (sgn p q) = signM N p q := by
  ext r s
  rw [signM_apply]
  simp only [_root_.signMatrix, Matrix.diagonal_apply]
  by_cases h : r = s
  · subst h
    simp only [if_true]
    unfold sgn
    by_cases h' : r.val ≤ p
    · rw [if_pos h', if_pos ((le_def _ _).2 h')]; simp
    · rw [if_neg h', if_neg (fun h'' => h' ((le_def _ _).1 h''))]; simp
  · simp [h]

theorem mem_unitaryPQ_iff' (g : Idx N p q → Idx N p q → N.C) :
    unitaryPQ N p q g ↔ (toMatrix N g)ᴴ * _root_.signMatrix (sgn p q) * toMatrix N g = _root_.signMatrix (sgn p q) := by
  rw [signMatrix_sgn, ← Matrix.star_eq_conjTranspose]
  exact mem_unitaryPQ_iff g

/-- **An element of the book's `U(p,q)` as an element of `U(diag ε)`.** -/
def toUS (g : Elem (unitaryPQ N p q)) : USign (sgn p q) :=
  U.of IsHermInvolution.isUnit (toMatrix N g.val) ((mem_unitaryPQ_iff' g.val).1 g.mem)

@[simp] theorem toUS_val (g : Elem (unitaryPQ N p q)) : ((toUS g : USign (sgn p q)) : Matrix _ _ ℂ) = toMatrix N g.val :=
  rfl

theorem sgn_ne_iff (r s : Idx N p q) : sgn p q r ≠ sgn p q s ↔
    (r.val ≤ p ∧ ¬ s.val ≤ p) ∨ (¬ r.val ≤ p ∧ s.val ≤ p) := by
  unfold sgn
  by_cases hr : r.val ≤ p <;> by_cases hs : s.val ≤ p <;> simp [hr, hs]

/-- **An element of the book's `K` as an element of the compact edition's `K`.** -/
def toK (k : Elem (maxCompact N p q)) : maxCompactU (sgn p q) :=
  ⟨toUS ⟨k.val, k.mem.1⟩, mem_maxCompactU.2 (mem_blockDiagAlg.2 fun r s h => by
    show complexHom N (k.val r s) = 0
    rw [k.mem.2 r s ((sgn_ne_iff r s).1 h)]
    exact map_zero _)⟩

@[simp] theorem kmat_toK (k : Elem (maxCompact N p q)) : kmat (toK k) = toMatrix N k.val := rfl

theorem kmat_isBlockDiag (hp : 0 < p) (hq : 0 < q) (k : maxCompactU (sgn p q)) :
    IsBlockDiag (emb hp hq) (kmat k) := by
  have h := mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2)
  intro a b
  have hne : sgn p q (emb hp hq (Sum.inl a)) ≠ sgn p q (emb hp hq (Sum.inr b)) := by
    rw [sgn_inl, sgn_inr]; decide
  exact ⟨h _ _ hne, h _ _ hne.symm⟩

theorem kmat_unitary (k : maxCompactU (sgn p q)) : star (kmat k) * kmat k = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (U_one_mem_unitaryGroup ⟨_, k.2⟩)

theorem blk₁_mem_unitarySet (hp : 0 < p) (hq : 0 < q) (k : maxCompactU (sgn p q)) :
    blk₁ (emb hp hq) (kmat k) ∈ unitarySet (Index N p) :=
  (blk_unitary (emb hp hq) (kmat_isBlockDiag hp hq k) (kmat_unitary k)).1

theorem blk₂_mem_unitarySet (hp : 0 < p) (hq : 0 < q) (k : maxCompactU (sgn p q)) :
    blk₂ (emb hp hq) (kmat k) ∈ unitarySet (Index N q) :=
  (blk_unitary (emb hp hq) (kmat_isBlockDiag hp hq k) (kmat_unitary k)).2

end Group

end TheoryLayer.Proofs.DiscreteSeries.Glue
