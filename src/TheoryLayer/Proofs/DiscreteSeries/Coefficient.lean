import Mathlib
import TheoryLayer.Proofs.HighestWeight.Schur
import TheoryLayer.Proofs.Imported.Compact.Lib.GLn.SchurModule.SchurOrthogonality

/-!
# The highest weight coefficient of a Schur module (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`.

* `exists_coeff_weylMat`: the twisted Schur matrix `weylMat κ E` (the model of an irreducible representation of
  `U(n)` in `TheoryLayer.Proofs.HighestWeight`) has a coefficient `ℓ(weylMat κ E (M) u)` equal to the product of
  principal minors `m_w(M)` of its highest weight `w`, from `weylRep_coeff_eq_prod_weightMinors` of the compact
  edition.
-/

noncomputable section

open Matrix Finset

namespace TheoryLayer.Proofs.DiscreteSeries.Coefficient

open TheoryLayer.Proofs.HighestWeight

variable {I : Type} [Fintype I]

theorem diagramWeight_apply (κ : Unit → ℕ → ℕ) (i : ℕ) :
    (diagramWeight (rankAt fun _ : Unit => I) κ ((), i) : ℤ) = part I κ i := by
  rw [part_eq]
  simp only [diagramWeight, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply, Prod.mk.injEq, true_and, smul_eq_mul, Fintype.univ_unit, Finset.sum_singleton]
  congr 1
  simp only [Finset.sum_ite_eq', Finset.mem_range, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext h
  simp only [mem_filter, mem_range, mem_Ioo, rankAt]
  omega


/-- **The highest weight coefficient of `weylMat`**: for a numbering `e` of the rows, some coefficient
`ℓ(weylMat κ E (M) u)` is `m_w(M)` for every invertible `M`, with `w_a = E + part(e a)`. -/
theorem exists_coeff_weylMat (κ : Unit → ℕ → ℕ) (E : ℤ) (e : I ≃ Fin (Fintype.card I)) :
    ∃ ℓ u : Idx I κ → ℂ, ∀ M : Matrix I I ℂ, M.det ≠ 0 →
      ℓ ⬝ᵥ (weylMat κ E M *ᵥ u) = weightMinors (fun a => E + (part I κ (e a) : ℤ)) M := by
  let p : ∀ τ : Unit, (fun _ : Unit => I) τ ≃ Fin (rankAt (fun _ : Unit => I) τ) := fun _ => e
  let v := weylEval (fun _ : Unit => I) κ (permArray (R := ℂ) fun x2 x3 => ((p x2 x3 : Fin _) : ℕ))
  refine ⟨v ᵥ* weylGramOver, v, fun M hM => ?_⟩
  let g : ∀ τ : Unit, GL ((fun _ : Unit => I) τ) ℂ := fun _ => (Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.2 hM))
  have h := weylRep_coeff_eq_prod_weightMinors (κ := κ) (e := fun _ => E) p g
  simp only at h
  rw [← dotProduct_mulVec]
  have hg : (weylRep κ (fun _ => E)) g = weylMat κ E M := by
    simp only [weylRep, MonoidHom.coe_mk, OneHom.coe_mk, Fintype.univ_unit, Finset.prod_singleton, weylMat]
    rw [Units.smul_def, Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply]
    rfl
  rw [hg] at h
  rw [h, Fintype.univ_unit, Finset.prod_singleton]
  congr 1


/-! ## Products of principal minors of block diagonal matrices -/

section Blocks

variable {n α β : Type} [Fintype n] [Fintype α] [Fintype β]

theorem weightMinors_submatrix (e : α ≃ n) (w : n → ℤ) (x : Matrix n n ℂ) :
    weightMinors (w ∘ e) (x.submatrix e e) = weightMinors w x := by
  unfold weightMinors
  congr 1
  funext t
  rw [det_submatrix_equiv_self]
  congr 1
  exact principalMinor_submatrix (p := fun i => t ≤ w i) e

theorem weightMinors_fromBlocks (w : α ⊕ β → ℤ) (x : Matrix α α ℂ) (y : Matrix β β ℂ) (hx : x.det ≠ 0)
    (hy : y.det ≠ 0) :
    weightMinors w (fromBlocks x 0 0 y) =
      weightMinors (fun i => w (Sum.inl i)) x * weightMinors (fun i => w (Sum.inr i)) y := by
  have hdet : (fromBlocks x 0 0 y).det = x.det * y.det := by convert det_fromBlocks_zero₂₁ x 0 y
  have hb := neg_sum_abs_le_and_le_sum_abs w
  set a := -∑ j, |w j|
  set b := ∑ j, |w j|
  rw [weightMinors_eq_det_zpow_mul_prod (by rw [hdet]; exact mul_ne_zero hx hy) a b hb,
    weightMinors_eq_det_zpow_mul_prod hx a b (fun i => hb (Sum.inl i)),
    weightMinors_eq_det_zpow_mul_prod hy a b (fun i => hb (Sum.inr i)), hdet, mul_zpow]
  simp only [principalMinor_fromBlocks, Finset.prod_mul_distrib]
  ring

theorem submatrix_eq_fromBlocks (e : α ⊕ β ≃ n) (k : Matrix n n ℂ)
    (hk : ∀ a b, k (e (Sum.inl a)) (e (Sum.inr b)) = 0 ∧ k (e (Sum.inr b)) (e (Sum.inl a)) = 0) :
    k.submatrix e e = fromBlocks (k.submatrix (fun a => e (Sum.inl a)) (fun a => e (Sum.inl a))) 0 0
      (k.submatrix (fun b => e (Sum.inr b)) (fun b => e (Sum.inr b))) := by
  ext (a | b) (a' | b') <;> simp [hk]

/-- **`m_w` of a block diagonal matrix** is the product of `m_w` of its blocks. -/
theorem weightMinors_block (e : α ⊕ β ≃ n) (w : n → ℤ) (k : Matrix n n ℂ)
    (hk : ∀ a b, k (e (Sum.inl a)) (e (Sum.inr b)) = 0 ∧ k (e (Sum.inr b)) (e (Sum.inl a)) = 0)
    (hdet : k.det ≠ 0) :
    weightMinors w k = weightMinors (fun a => w (e (Sum.inl a)))
        (k.submatrix (fun a => e (Sum.inl a)) (fun a => e (Sum.inl a))) *
      weightMinors (fun b => w (e (Sum.inr b))) (k.submatrix (fun b => e (Sum.inr b)) (fun b => e (Sum.inr b))) := by
  rw [← weightMinors_submatrix e w k, submatrix_eq_fromBlocks e k hk]
  have hd : (k.submatrix e e).det = (k.submatrix (fun a => e (Sum.inl a)) (fun a => e (Sum.inl a))).det *
      (k.submatrix (fun b => e (Sum.inr b)) (fun b => e (Sum.inr b))).det := by
    rw [submatrix_eq_fromBlocks e k hk]; convert det_fromBlocks_zero₂₁ _ 0 _
  rw [det_submatrix_equiv_self] at hd
  rw [hd] at hdet
  exact weightMinors_fromBlocks _ _ _ (left_ne_zero_of_mul hdet) (right_ne_zero_of_mul hdet)

end Blocks

end TheoryLayer.Proofs.DiscreteSeries.Coefficient
