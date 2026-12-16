import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Glue
import TheoryLayer.Proofs.DiscreteSeries.Span
import TheoryLayer.Proofs.DiscreteSeries.Coefficient

/-!
# All coefficients of an excluded `K`-type kill `ψ` (Mathlib only, with blocks)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Equations`. `K = U(p) × U(q)` contains the
subgroups `K₁ = U(p) × 1` and `K₂ = 1 × U(q)` (`subK₁`, `subK₂`; every unitary block arises, `exists_blkElem`). If
the product of principal minors `m_ν` kills `ψ` and `ν` is the highest weight of `S₁ ⊗ S₂` (Schur models of the two
blocks), then every coefficient `S₁(k_p)_{a a'} S₂(k_q)_{b b'}` kills `ψ` (`kills_entries`), by
`Span.mem_of_coeff` applied to each block.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.KTypes

open TheoryLayer.Sets (Pair)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Psi (kmat Kills killsSubmodule)
open TheoryLayer.Proofs.LieAlgebra (unitarySet)
open Matrix

set_option linter.unusedSectionVars false

variable {n α β : Type} [Fintype n] [Fintype α] [Fintype β] (e : α ⊕ β ≃ n) {ε : n → ℤˣ}
  (hε₁ : ∀ a, ε (e (Sum.inl a)) = 1) (hε₂ : ∀ b, ε (e (Sum.inr b)) = -1)

include hε₁ hε₂ in
theorem signMatrix_submatrix : (_root_.signMatrix ε).submatrix e e = fromBlocks 1 0 0 (-1) := by
  ext (a | b) (a' | b') <;> simp [_root_.signMatrix, Matrix.diagonal_apply, hε₁, hε₂, Matrix.one_apply, apply_ite]

theorem submatrix_injective {X Y : Matrix n n ℂ} (h : X.submatrix e e = Y.submatrix e e) : X = Y := by
  have := congrArg (fun Z => Z.submatrix e.symm e.symm) h
  simpa using this

/-- The block diagonal matrix with blocks `M`, `M'`. -/
def blkMat (M : Matrix α α ℂ) (M' : Matrix β β ℂ) : Matrix n n ℂ := (fromBlocks M 0 0 M').submatrix e.symm e.symm

theorem blkMat_submatrix (M : Matrix α α ℂ) (M' : Matrix β β ℂ) : (blkMat e M M').submatrix e e = fromBlocks M 0 0 M' := by
  ext x y; simp [blkMat]

include hε₁ hε₂ in
theorem blkMat_mem_U {M : Matrix α α ℂ} {M' : Matrix β β ℂ} (hM : star M * M = 1) (hM' : star M' * M' = 1) :
    (blkMat e M M')ᴴ * _root_.signMatrix ε * blkMat e M M' = _root_.signMatrix ε := by
  apply submatrix_injective e
  rw [← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e, ← conjTranspose_submatrix,
    blkMat_submatrix, signMatrix_submatrix e hε₁ hε₂, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [← star_eq_conjTranspose, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, hM, hM', conjTranspose_zero, neg_zero]

theorem blkMat_mem_U1 {M : Matrix α α ℂ} {M' : Matrix β β ℂ} (hM : star M * M = 1) (hM' : star M' * M' = 1) :
    (blkMat e M M')ᴴ * 1 * blkMat e M M' = 1 := by
  rw [Matrix.mul_one]
  apply submatrix_injective e
  rw [← submatrix_mul_equiv _ _ e e e, ← conjTranspose_submatrix, blkMat_submatrix, submatrix_one_equiv,
    fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  simp only [← star_eq_conjTranspose, hM, hM', fromBlocks_one]
  convert rfl

include hε₁ hε₂ in
/-- **The element of `K` with blocks `M`, `M'`.** -/
def blkElem {M : Matrix α α ℂ} {M' : Matrix β β ℂ} (hM : star M * M = 1) (hM' : star M' * M' = 1) :
    maxCompactU ε :=
  ⟨U.of IsHermInvolution.isUnit (blkMat e M M') (blkMat_mem_U e hε₁ hε₂ hM hM'), by
    show _ ∈ (U 1).subgroupOf (USign ε)
    rw [Subgroup.mem_subgroupOf]
    exact blkMat_mem_U1 e hM hM'⟩

theorem kmat_blkElem {M : Matrix α α ℂ} {M' : Matrix β β ℂ} (hM : star M * M = 1) (hM' : star M' * M' = 1) :
    kmat (blkElem e hε₁ hε₂ hM hM') = blkMat e M M' := rfl

theorem blk_blkMat (M : Matrix α α ℂ) (M' : Matrix β β ℂ) :
    blk₁ e (blkMat e M M') = M ∧ blk₂ e (blkMat e M M') = M' := by
  constructor <;> (ext; simp [blk₁, blk₂, blkMat])


/-! ## The subgroups `U(p) × 1` and `1 × U(q)` -/

variable (hblk : ∀ k : maxCompactU ε, IsBlockDiag e (kmat k))

theorem kmat_inv (k : maxCompactU ε) : kmat k⁻¹ = star (kmat k) := by
  show ((k.1.1⁻¹ : GL n ℂ) : Matrix n n ℂ) = _
  rw [Matrix.coe_units_inv, maxCompactU.coe_inv, star_eq_conjTranspose]

include hblk in
/-- `U(p) × 1`. -/
def subK₁ : Subgroup (maxCompactU ε) where
  carrier := {k | blk₂ e (kmat k) = 1}
  mul_mem' {a b} ha hb := by
    show blk₂ e (kmat (a * b)) = 1
    rw [show kmat (a * b) = kmat a * kmat b from rfl, (blk_mul e (hblk a) (hblk b)).2]
    rw [show blk₂ e (kmat a) = 1 from ha, show blk₂ e (kmat b) = 1 from hb, Matrix.mul_one]
  one_mem' := (blk_one e).2
  inv_mem' {a} ha := by
    show blk₂ e (kmat a⁻¹) = 1
    rw [kmat_inv, (blk_star e _).2, show blk₂ e (kmat a) = 1 from ha, star_one]

include hblk in
/-- `1 × U(q)`. -/
def subK₂ : Subgroup (maxCompactU ε) where
  carrier := {k | blk₁ e (kmat k) = 1}
  mul_mem' {a b} ha hb := by
    show blk₁ e (kmat (a * b)) = 1
    rw [show kmat (a * b) = kmat a * kmat b from rfl, (blk_mul e (hblk a) (hblk b)).1]
    rw [show blk₁ e (kmat a) = 1 from ha, show blk₁ e (kmat b) = 1 from hb, Matrix.mul_one]
  one_mem' := (blk_one e).1
  inv_mem' {a} ha := by
    show blk₁ e (kmat a⁻¹) = 1
    rw [kmat_inv, (blk_star e _).1, show blk₁ e (kmat a) = 1 from ha, star_one]

theorem star_one_mul_one {γ : Type} [Fintype γ] [DecidableEq γ] : star (1 : Matrix γ γ ℂ) * 1 = 1 := by
  rw [star_one, Matrix.mul_one]

include hε₁ hε₂ in
/-- **Every unitary block arises in `U(p) × 1`.** -/
theorem exists_subK₁ {M : Matrix α α ℂ} (hM : M ∈ unitarySet α) :
    ∃ h ∈ subK₁ e hblk, blk₁ e (kmat h) = M :=
  ⟨blkElem e hε₁ hε₂ hM star_one_mul_one, (blk_blkMat e M 1).2, (blk_blkMat e M 1).1⟩

include hε₁ hε₂ in
/-- **Every unitary block arises in `1 × U(q)`.** -/
theorem exists_subK₂ {M : Matrix β β ℂ} (hM : M ∈ unitarySet β) :
    ∃ h ∈ subK₂ e hblk, blk₂ e (kmat h) = M :=
  ⟨blkElem e hε₁ hε₂ star_one_mul_one hM, (blk_blkMat e 1 M).1, (blk_blkMat e 1 M).2⟩

/-! ## All coefficients -/

include hε₁ hε₂ hblk in
/-- **All coefficients of an excluded `K`-type kill `ψ`.** -/
theorem kills_entries (l : HCParam ε) {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁ : Matrix α α ℂ → Matrix d₁ d₁ ℂ) (S₂ : Matrix β β ℂ → Matrix d₂ d₂ ℂ)
    (hS₁ : ∀ M M', S₁ (M * M') = S₁ M * S₁ M') (hS₁' : S₁ 1 = 1)
    (hS₂ : ∀ M M', S₂ (M * M') = S₂ M * S₂ M') (hS₂' : S₂ 1 = 1)
    (hirr₁ : ∀ V : Submodule ℂ (d₁ → ℂ), (∀ M ∈ unitarySet α, ∀ v ∈ V, S₁ M *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (hirr₂ : ∀ V : Submodule ℂ (d₂ → ℂ), (∀ M ∈ unitarySet β, ∀ v ∈ V, S₂ M *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    {ℓ₁ u₁ : d₁ → ℂ} {ℓ₂ u₂ : d₂ → ℂ} (hℓ₁ : ℓ₁ ≠ 0) (hu₁ : u₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0) (hu₂ : u₂ ≠ 0)
    (ν : n → ℤ) (hcoef : ∀ k : maxCompactU ε, (ℓ₁ ⬝ᵥ (S₁ (blk₁ e (kmat k)) *ᵥ u₁)) *
      (ℓ₂ ⬝ᵥ (S₂ (blk₂ e (kmat k)) *ᵥ u₂)) = weightMinors ν (kmat k))
    (hkill : Kills l (fun k => weightMinors ν (kmat k))) (a a' : d₁) (b b' : d₂) :
    Kills l (fun k => S₁ (blk₁ e (kmat k)) a a' * S₂ (blk₂ e (kmat k)) b b') := by
  have hP : ∀ c ∈ killsSubmodule l, ∀ k₁ k₂ : maxCompactU ε, (fun k => c (k₁ * k * k₂)) ∈ killsSubmodule l :=
    fun c hc k₁ k₂ => Psi.Kills.translate l hc k₁ k₂
  have hkm : ∀ k k' : maxCompactU ε, kmat (k * k') = kmat k * kmat k' := fun _ _ => rfl
  -- first block
  have h1 := Span.mem_of_coeff (killsSubmodule l) hP (fun k => S₁ (blk₁ e (kmat k)))
    (fun k k' => by simp only [hkm, (blk_mul e (hblk k) (hblk k')).1, hS₁])
    (by simp only [show kmat (1 : maxCompactU ε) = 1 from rfl, (blk_one e).1, hS₁'])
    (subK₁ e hblk) (fun V hV => hirr₁ V fun M hM v hv => by
      obtain ⟨h, hh, rfl⟩ := exists_subK₁ e (hε₁ := hε₁) (hε₂ := hε₂) (hblk := hblk) hM
      exact hV h hh v hv)
    (fun k => ℓ₂ ⬝ᵥ (S₂ (blk₂ e (kmat k)) *ᵥ u₂))
    (fun h hh k => by
      have hh' : blk₂ e (kmat h) = 1 := hh
      refine ⟨?_, ?_⟩
      · simp only [hkm, (blk_mul e (hblk h) (hblk k)).2, hh', Matrix.one_mul]
      · simp only [hkm, (blk_mul e (hblk k) (hblk h)).2, hh', Matrix.mul_one])
    hℓ₁ hu₁ (by
      show (fun k => (ℓ₁ ⬝ᵥ (S₁ (blk₁ e (kmat k)) *ᵥ u₁)) * (ℓ₂ ⬝ᵥ (S₂ (blk₂ e (kmat k)) *ᵥ u₂))) ∈
        killsSubmodule l
      simp_rw [hcoef]
      exact hkill) a a'
  -- second block
  have h2 := Span.mem_of_coeff (killsSubmodule l) hP (fun k => S₂ (blk₂ e (kmat k)))
    (fun k k' => by simp only [hkm, (blk_mul e (hblk k) (hblk k')).2, hS₂])
    (by simp only [show kmat (1 : maxCompactU ε) = 1 from rfl, (blk_one e).2, hS₂'])
    (subK₂ e hblk) (fun V hV => hirr₂ V fun M hM v hv => by
      obtain ⟨h, hh, rfl⟩ := exists_subK₂ e (hε₁ := hε₁) (hε₂ := hε₂) (hblk := hblk) hM
      exact hV h hh v hv)
    (fun k => S₁ (blk₁ e (kmat k)) a a')
    (fun h hh k => by
      have hh' : blk₁ e (kmat h) = 1 := hh
      refine ⟨?_, ?_⟩
      · simp only [hkm, (blk_mul e (hblk h) (hblk k)).1, hh', Matrix.one_mul]
      · simp only [hkm, (blk_mul e (hblk k) (hblk h)).1, hh', Matrix.mul_one])
    hℓ₂ hu₂ (by
      have : Span.coefMap (fun k : maxCompactU ε => S₂ (blk₂ e (kmat k)))
          (fun k : maxCompactU ε => S₁ (blk₁ e (kmat k)) a a') ℓ₂ u₂ =
          fun k : maxCompactU ε => S₁ (blk₁ e (kmat k)) a a' * (ℓ₂ ⬝ᵥ (S₂ (blk₂ e (kmat k)) *ᵥ u₂)) := by
        funext k; simp [Span.coefMap, mul_comm]
      rw [this]
      exact h1) b b'
  have e' : (fun k : maxCompactU ε => S₁ (blk₁ e (kmat k)) a a' * S₂ (blk₂ e (kmat k)) b b') =
      fun k : maxCompactU ε => S₂ (blk₂ e (kmat k)) b b' * S₁ (blk₁ e (kmat k)) a a' := by
    funext k; ring
  rw [e']
  exact h2

end TheoryLayer.Proofs.DiscreteSeries.KTypes
