import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Tensor

/-!
# The operator `X ⊠ Y` on the derivative tensors, and separation for tensor products

Untrusted proof code. Mathlib, with the tensor product of matrices indexed by the book's pairs (`kronC`).

The derivative tensors of the book `DiscreteSeries` are vectors indexed by the pairs `((α, i), (β, j))`: elements of
`(ℂ^JA ⊗ ℂ^ι) ⊗ (ℂ^JB ⊗ ℂ^κ)`. For matrices `X` over `End(ℂ^JA)` indexed by `ι` and `Y` over `End(ℂ^JB)` indexed by
`κ`:

* `box X Y H = (flat X ⊗ flat Y) H`, with `flat` of `Flat.lean`. Entry by entry (`box_apply`):
  `(box X Y H) ((α, i), (β, j)) = Σ_{i', j'} ((X i i' ⊗ Y j j') H_{i' j'}) (α, β)`, where `H_{i' j'}` is the vector
  `(α', β') ↦ H ((α', i'), (β', j'))` and `X i i' ⊗ Y j j'` is the tensor product of the two matrices
  (`box_apply_sum` writes out the four sums).
* `box` is multiplicative (`box_mul`: `box (X X') (Y Y') H = box X Y (box X' Y' H)`, `box_one`), linear in `H`
  (`box_add`, `box_smul`) and additive in `X` and in `Y` (`box_add_left`, `box_add_right`, `box_sum_left`,
  `box_sum_right`, `box_zero_left`, `box_zero_right`).

Separation:

* `kronC_mulVec_apply`: `((M ⊗ M') H) (x, y) = (M Ĥ M'ᵀ) x y` for the matrix `Ĥ x y = H (x, y)`.
* `mul_eq_zero_of_separated`: let `P` be an idempotent matrix and `F` a family of matrices such that every `x ≠ 0`
  with `P x = x` has `φ x ≠ 0` for some `φ` in `F`. If `φ P K = 0` for all `φ` in `F`, then `P K = 0` (apply the
  assumption to the columns of `P K`).
* `kronC_mulVec_eq_zero_of_separated`: the same for two such pairs `(P, F₁)`, `(Q, F₂)` and a vector `H` indexed by
  pairs: if `((φ₁ P) ⊗ (φ₂ Q)) H = 0` for all `φ₁` in `F₁` and `φ₂` in `F₂`, then `(P ⊗ Q) H = 0`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open TheoryLayer.Sets (Pair)
open TheoryLayer.Proofs.DiscreteSeries.Glue (kronC kronC_mul kronC_one sum_pair)
open TheoryLayer.Proofs.DiscreteSeries.Infinitesimal (kronC_add_left kronC_add_right kronC_zero_left kronC_zero_right)
open Matrix

/- In this file the equality of a linearly ordered index set is decided as in the folder `Pieri`. -/
attribute [local instance 200] LinearOrder.toDecidableEq

/-! ## Separation -/

section Separated

variable {X Y C D : Type} [Fintype X] [Fintype Y]

/-- `((M ⊗ M') H) (x, y) = (M Ĥ M'ᵀ) x y`, where `Ĥ x y = H (x, y)`. -/
theorem kronC_mulVec_apply [Fintype (Pair X Y)] (M : Matrix C X ℂ) (M' : Matrix D Y ℂ) (H : Pair X Y → ℂ) (c : C)
    (d : D) : (kronC M M' *ᵥ H) ⟨c, d⟩ = (M * Matrix.of (fun u v => H ⟨u, v⟩) * M'ᵀ) c d := by
  simp only [mulVec, dotProduct, kronC, sum_pair, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  ring

/-- If the matrices of a family `F` separate the vectors fixed by the idempotent `P`, and `φ P K = 0` for all `φ` in
`F`, then `P K = 0`. -/
theorem mul_eq_zero_of_separated [DecidableEq Y] {P : Matrix X X ℂ} (hPP : P * P = P) (F : Matrix C X ℂ → Prop)
    (hF : ∀ x : X → ℂ, x ≠ 0 → P *ᵥ x = x → ∃ φ, F φ ∧ φ *ᵥ x ≠ 0) (K : Matrix X Y ℂ)
    (h : ∀ φ, F φ → φ * P * K = 0) : P * K = 0 := by
  ext x y
  by_contra hne
  set c : X → ℂ := (P * K) *ᵥ Pi.single y 1 with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hne
    have h1 := congrFun h0 x
    rw [hc, Matrix.mulVec_single_one] at h1
    exact h1
  have hPc : P *ᵥ c = c := by
    rw [hc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPP]
  obtain ⟨φ, hφ, hφc⟩ := hF c hc0 hPc
  apply hφc
  rw [hc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h φ hφ, Matrix.zero_mulVec]

/-- **Separation for tensor products.** If the families `F₁`, `F₂` separate the vectors fixed by the idempotents `P`,
`Q`, and `((φ₁ P) ⊗ (φ₂ Q)) H = 0` for all `φ₁` in `F₁` and `φ₂` in `F₂`, then `(P ⊗ Q) H = 0`. -/
theorem kronC_mulVec_eq_zero_of_separated [DecidableEq X] [DecidableEq Y] [Fintype D] [DecidableEq D]
    [Fintype (Pair X Y)] {P : Matrix X X ℂ} {Q : Matrix Y Y ℂ} (hPP : P * P = P) (hQQ : Q * Q = Q)
    (F₁ : Matrix C X ℂ → Prop) (F₂ : Matrix D Y ℂ → Prop)
    (hF₁ : ∀ x : X → ℂ, x ≠ 0 → P *ᵥ x = x → ∃ φ, F₁ φ ∧ φ *ᵥ x ≠ 0)
    (hF₂ : ∀ y : Y → ℂ, y ≠ 0 → Q *ᵥ y = y → ∃ φ, F₂ φ ∧ φ *ᵥ y ≠ 0) (H : Pair X Y → ℂ)
    (hH : ∀ φ₁ φ₂, F₁ φ₁ → F₂ φ₂ → kronC (φ₁ * P) (φ₂ * Q) *ᵥ H = 0) : kronC P Q *ᵥ H = 0 := by
  set Hm : Matrix X Y ℂ := Matrix.of fun u v => H ⟨u, v⟩ with hHm
  have h1 : ∀ φ₁ φ₂, F₁ φ₁ → F₂ φ₂ → φ₁ * P * Hm * (φ₂ * Q)ᵀ = 0 := by
    intro φ₁ φ₂ h₁ h₂
    ext c d
    have h := congrFun (hH φ₁ φ₂ h₁ h₂) ⟨c, d⟩
    rw [kronC_mulVec_apply] at h
    exact h
  have h2 : ∀ φ₂, F₂ φ₂ → P * (Hm * (φ₂ * Q)ᵀ) = 0 := fun φ₂ h₂ =>
    mul_eq_zero_of_separated hPP F₁ hF₁ _ fun φ₁ h₁ => by
      rw [← Matrix.mul_assoc]
      exact h1 φ₁ φ₂ h₁ h₂
  have h3 : ∀ φ₂, F₂ φ₂ → φ₂ * Q * (P * Hm)ᵀ = 0 := by
    intro φ₂ h₂
    have h := congrArg Matrix.transpose (h2 φ₂ h₂)
    rw [← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    exact h
  have h4 : Q * (P * Hm)ᵀ = 0 := mul_eq_zero_of_separated hQQ F₂ hF₂ _ h3
  have h5 : P * Hm * Qᵀ = 0 := by
    have h := congrArg Matrix.transpose h4
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    exact h
  funext x
  have h6 := kronC_mulVec_apply P Q H x.fst x.snd
  rw [← hHm, h5] at h6
  exact h6

end Separated

/-! ## The operator `box` -/

section Box

variable {ι κ JA JB : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype (Pair JA ι)]
  [DecidableEq (Pair JA ι)] [Fintype (Pair JB κ)] [DecidableEq (Pair JB κ)]
  [Fintype (Pair (Pair JA ι) (Pair JB κ))]

/-- **The operator `X ⊠ Y`** on the vectors indexed by the pairs `((α, i), (β, j))`, for a matrix `X` over
`End(ℂ^JA)` indexed by `ι` and a matrix `Y` over `End(ℂ^JB)` indexed by `κ`. -/
def box (X : Matrix ι ι (Module.End ℂ (JA → ℂ))) (Y : Matrix κ κ (Module.End ℂ (JB → ℂ)))
    (H : Pair (Pair JA ι) (Pair JB κ) → ℂ) : Pair (Pair JA ι) (Pair JB κ) → ℂ :=
  kronC (flat X) (flat Y) *ᵥ H

variable (X X' : Matrix ι ι (Module.End ℂ (JA → ℂ))) (Y Y' : Matrix κ κ (Module.End ℂ (JB → ℂ)))
  (H H' : Pair (Pair JA ι) (Pair JB κ) → ℂ)

theorem box_mul : box (X * X') (Y * Y') H = box X Y (box X' Y' H) := by
  unfold box
  rw [flat_mul, flat_mul, ← kronC_mul, Matrix.mulVec_mulVec]

theorem box_one [DecidableEq (Pair (Pair JA ι) (Pair JB κ))] :
    box (1 : Matrix ι ι (Module.End ℂ (JA → ℂ))) (1 : Matrix κ κ (Module.End ℂ (JB → ℂ))) H = H := by
  unfold box
  rw [flat_one, flat_one, kronC_one, Matrix.one_mulVec]

theorem box_add : box X Y (H + H') = box X Y H + box X Y H' :=
  Matrix.mulVec_add _ _ _

theorem box_smul (c : ℂ) : box X Y (c • H) = c • box X Y H :=
  Matrix.mulVec_smul _ _ _

theorem box_zero : box X Y (0 : Pair (Pair JA ι) (Pair JB κ) → ℂ) = 0 :=
  Matrix.mulVec_zero _

theorem box_add_left : box (X + X') Y H = box X Y H + box X' Y H := by
  unfold box
  rw [flat_add, kronC_add_left, Matrix.add_mulVec]

theorem box_add_right : box X (Y + Y') H = box X Y H + box X Y' H := by
  unfold box
  rw [flat_add, kronC_add_right, Matrix.add_mulVec]

theorem box_zero_left : box (0 : Matrix ι ι (Module.End ℂ (JA → ℂ))) Y H = 0 := by
  unfold box
  rw [flat_zero, kronC_zero_left, Matrix.zero_mulVec]

theorem box_zero_right : box X (0 : Matrix κ κ (Module.End ℂ (JB → ℂ))) H = 0 := by
  unfold box
  rw [flat_zero, kronC_zero_right, Matrix.zero_mulVec]

theorem box_sum_left {τ : Type} (s : Finset τ) (Z : τ → Matrix ι ι (Module.End ℂ (JA → ℂ))) :
    box (∑ k ∈ s, Z k) Y H = ∑ k ∈ s, box (Z k) Y H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box_zero_left]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, box_add_left, ih]

theorem box_sum_right {τ : Type} (s : Finset τ) (Z : τ → Matrix κ κ (Module.End ℂ (JB → ℂ))) :
    box X (∑ k ∈ s, Z k) H = ∑ k ∈ s, box X (Z k) H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box_zero_right]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, box_add_right, ih]

variable [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]

/-- **The entries of `box X Y H`**, written out. -/
theorem box_apply_sum (α : JA) (i : ι) (β : JB) (j : κ) :
    box X Y H ⟨⟨α, i⟩, ⟨β, j⟩⟩ = ∑ i', ∑ j', ∑ α', ∑ β',
      LinearMap.toMatrix' (X i i') α α' * LinearMap.toMatrix' (Y j j') β β' * H ⟨⟨α', i'⟩, ⟨β', j'⟩⟩ := by
  unfold box
  simp only [mulVec, dotProduct, kronC, sum_pair, flat_apply]
  calc ∑ α', ∑ i', ∑ β', ∑ j', LinearMap.toMatrix' (X i i') α α' * LinearMap.toMatrix' (Y j j') β β' *
        H ⟨⟨α', i'⟩, ⟨β', j'⟩⟩
      = ∑ i', ∑ α', ∑ j', ∑ β', LinearMap.toMatrix' (X i i') α α' * LinearMap.toMatrix' (Y j j') β β' *
        H ⟨⟨α', i'⟩, ⟨β', j'⟩⟩ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun α' _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i' _ => Finset.sum_comm

/-- **The entries of `box X Y H`**: `(box X Y H) ((α, i), (β, j)) = Σ_{i', j'} ((X i i' ⊗ Y j j') H_{i' j'}) (α, β)`,
where `H_{i' j'} (α', β') = H ((α', i'), (β', j'))`. -/
theorem box_apply [Fintype (Pair JA JB)] (α : JA) (i : ι) (β : JB) (j : κ) :
    box X Y H ⟨⟨α, i⟩, ⟨β, j⟩⟩ = ∑ i', ∑ j',
      (kronC (LinearMap.toMatrix' (X i i')) (LinearMap.toMatrix' (Y j j')) *ᵥ
        fun z : Pair JA JB => H ⟨⟨z.fst, i'⟩, ⟨z.snd, j'⟩⟩) ⟨α, β⟩ := by
  rw [box_apply_sum]
  simp only [mulVec, dotProduct, kronC, sum_pair]

end Box

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
