import Mathlib
import TheoryLayer.Proofs.Imported.Compact.Lib.GLn.Branching.Branching
import TheoryLayer.Proofs.Imported.Compact.Lib.GLn.SchurModule.SchurContinuous
import TheoryLayer.Proofs.Imported.Compact.Lib.Adelic.CuspForms.DeltaForms

/-!
# Schur modules of `GL(I, ℂ)` for the book `HighestWeight`

Untrusted proof code, without the books. For a finite type `I` of rows and column multiplicities `κ`, the compact
edition of the proof of the Riemann hypothesis provides the Schur matrices `schur κ M`, indexed by the standard
tableaux `WeylIndex I κ`. This file collects, over `ℂ` and for one place (`Φ = Unit`), what the book needs: the
Schur matrices of unitary matrices leave no proper non-zero subspace invariant (`schur_irreducible`), the Schur
matrix of a diagonal matrix is diagonal (`schur_diagonal_unit`), one tableau has the weight of the partition
(`exists_highest_index`), and the weight of every tableau is dominated by it (`tableauWeight_dominated`).
-/

namespace TheoryLayer.Proofs.HighestWeight

open Matrix Finset PolyRep
open scoped ComplexOrder
open Classical

noncomputable section

variable {I : Type} [Fintype I] (κ : Unit → ℕ → ℕ)

/-- The index type of the Schur module: families (over the one place) of standard tableaux. -/
abbrev Idx (I : Type) [Fintype I] (κ : Unit → ℕ → ℕ) : Type := WeylIndexFam (fun _ : Unit => I) κ

/-- The Schur matrix of one square matrix. -/
abbrev schur1 (M : Matrix I I ℂ) : Matrix (Idx I κ) (Idx I κ) ℂ := schur κ (fun _ : Unit => M)

/-- The partition attached to `κ`: `part κ j = ∑ j < h < |I|, κ h`. -/
abbrev part (I : Type) [Fintype I] (κ : Unit → ℕ → ℕ) (j : ℕ) : ℕ :=
  diagramWeight (rankAt (fun _ : Unit => I)) κ ((), j)

theorem part_eq (j : ℕ) : part I κ j = ∑ h ∈ Finset.Ioo j (Fintype.card I), κ () h :=
  diagramWeight_apply ..

theorem schur1_one : schur1 κ (1 : Matrix I I ℂ) = 1 := schur_one _ (fun _ => rfl)

theorem schur1_mul (A B : Matrix I I ℂ) : schur1 κ (A * B) = schur1 κ A * schur1 κ B :=
  schur_mul_left (n := fun _ : Unit => I) (n' := fun _ : Unit => I) FitsRanks.refl (fun _ => B) (fun _ => A)

/-- The Schur matrix of a diagonal matrix is diagonal. -/
theorem schur1_diagonal (x : I → ℂ) :
    schur1 κ (diagonal x) = diagonal fun i : Idx I κ => ∏ a, x a ^ tableauWeight i () a := by
  have h := schur_diagonal (κ := κ) (n := fun _ : Unit => I) (fun _ => x)
  rw [show schur1 κ (diagonal x) = schur κ (fun τ : Unit => diagonal ((fun _ : Unit => x) τ)) from rfl, h]
  congr 1
  funext i
  simp

/-- The Schur matrices of unitary matrices preserve the Gram form. -/
theorem schur1_unitary (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) :
    (schur1 κ M)ᴴ * ((weylGramOver : Matrix (Idx I κ) (Idx I κ) ℂ) * schur1 κ M) = weylGramOver := by
  have h := schur_conjTranspose_weylGram_schur (κ := κ) (n := fun _ : Unit => I) (n' := fun _ : Unit => I)
    FitsRanks.refl (fun _ => M) (fun _ => M)
  rw [schurDetExp_self] at h
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_smul] at h
  rw [show schur1 κ M = schur κ (fun _ : Unit => M) from rfl, h, hM]
  show _ * schur1 κ 1 = _
  rw [schur1_one, mul_one]

/-- The space of the Schur module, with the inner product of the Gram matrix. -/
def GramSpace (I : Type) [Fintype I] (κ : Unit → ℕ → ℕ) : Type := Idx I κ → ℂ

instance : NormedAddCommGroup (GramSpace I κ) :=
  Matrix.toNormedAddCommGroup (weylGramOver : Matrix (Idx I κ) (Idx I κ) ℂ) weylGram_posDef

instance : InnerProductSpace ℂ (GramSpace I κ) :=
  Matrix.toInnerProductSpace (weylGramOver : Matrix (Idx I κ) (Idx I κ) ℂ) weylGram_posDef.posSemidef

instance : FiniteDimensional ℂ (GramSpace I κ) := inferInstanceAs (FiniteDimensional ℂ (Idx I κ → ℂ))

/-- The Schur matrices of unitary matrices preserve the Gram form, on vectors. -/
theorem gram_isometry (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) (x y : Idx I κ → ℂ) :
    ((weylGramOver : Matrix (Idx I κ) (Idx I κ) ℂ) *ᵥ (schur1 κ M *ᵥ y)) ⬝ᵥ star (schur1 κ M *ᵥ x) =
      ((weylGramOver : Matrix (Idx I κ) (Idx I κ) ℂ) *ᵥ y) ⬝ᵥ star x := by
  rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
    schur1_unitary κ M hM, dotProduct_comm]

theorem schur1_inv (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) (x : Idx I κ → ℂ) :
    schur1 κ Mᴴ *ᵥ (schur1 κ M *ᵥ x) = x := by
  rw [mulVec_mulVec, ← schur1_mul, hM, schur1_one, one_mulVec]

/-- The Schur matrix as a linear map of the space with the Gram inner product. -/
def gramMap (M : Matrix I I ℂ) : GramSpace I κ →ₗ[ℂ] GramSpace I κ :=
  (Matrix.toLin' (schur1 κ M) : (Idx I κ → ℂ) →ₗ[ℂ] (Idx I κ → ℂ))

theorem gramMap_inner (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) (x y : GramSpace I κ) :
    inner ℂ (gramMap κ M x) (gramMap κ M y) = inner ℂ x y :=
  gram_isometry κ M hM x y

theorem gramMap_inv (M : Matrix I I ℂ) (hM : Mᴴ * M = 1) (x : GramSpace I κ) :
    gramMap κ Mᴴ (gramMap κ M x) = x :=
  schur1_inv κ M hM x

/-- A subspace invariant under the Schur matrices of unitary matrices, in the space with the Gram inner product. -/
theorem gram_irreducible (S : Submodule ℂ (GramSpace I κ))
    (hS : ∀ M : Matrix I I ℂ, Mᴴ * M = 1 → ∀ v ∈ S, gramMap κ M v ∈ S) :
    (∀ v ∈ S, v = 0) ∨ ∀ v, v ∈ S := by
  -- the orthogonal complement is invariant
  have hSo : ∀ M : Matrix I I ℂ, Mᴴ * M = 1 → ∀ v ∈ Sᗮ, gramMap κ M v ∈ Sᗮ := by
    intro M hM v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have hM' : Mᴴᴴ * Mᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hM
    have h := gramMap_inner κ Mᴴ hM' u (gramMap κ M v)
    rw [gramMap_inv κ M hM] at h
    exact h.symm.trans (hv _ (hS _ hM' u hu))
  -- the orthogonal projection commutes with the Schur matrices
  have hcomm : ∀ M : Matrix I I ℂ, Mᴴ * M = 1 → ∀ v,
      S.starProjection (gramMap κ M v) = gramMap κ M (S.starProjection v) := by
    intro M hM v
    refine Submodule.eq_starProjection_of_mem_orthogonal (hS M hM _ (Submodule.starProjection_apply_mem S v)) ?_
    rw [← map_sub]
    exact hSo M hM _ (Submodule.sub_starProjection_mem_orthogonal v)
  let P : (Idx I κ → ℂ) →ₗ[ℂ] (Idx I κ → ℂ) := (S.starProjection : GramSpace I κ →ₗ[ℂ] GramSpace I κ)
  have hP : ∀ v : GramSpace I κ, P v = S.starProjection v := fun _ => rfl
  obtain ⟨c, hc⟩ := scalar_of_commute_schur (κ := κ) (n := fun _ : Unit => I) (T := LinearMap.toMatrix' P)
    (fun g hg => by
      have hg' : g = fun _ : Unit => g () := by funext ⟨⟩; rfl
      rw [hg']
      show LinearMap.toMatrix' P * schur1 κ (g ()) = schur1 κ (g ()) * LinearMap.toMatrix' P
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      refine LinearMap.ext fun v => ?_
      exact hcomm (g ()) (hg ()) v)
  have hPc' : ∀ v : Idx I κ → ℂ, P v = c • v := by
    intro v
    have h1 : Matrix.toLin' (LinearMap.toMatrix' P) v = Matrix.toLin' (Matrix.scalar _ c) v := by rw [hc]
    rw [Matrix.toLin'_toMatrix'] at h1
    rw [h1, Matrix.toLin'_apply]
    simp [Matrix.scalar_apply]
  have hPc : ∀ v : GramSpace I κ, S.starProjection v = c • v := fun v => hPc' v
  by_cases hc0 : c = 0
  · left
    intro v hv
    have h1 : S.starProjection v = v := Submodule.starProjection_eq_self_iff.2 hv
    rw [← h1, hPc, hc0, zero_smul]
  · right
    intro v
    have h1 : c • v ∈ S := by rw [← hPc]; exact Submodule.starProjection_apply_mem S v
    have h2 := S.smul_mem c⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2

/-- **Irreducibility.** A subspace invariant under the Schur matrices of all unitary matrices is zero or everything. -/
theorem schur_irreducible (S : Submodule ℂ (Idx I κ → ℂ))
    (hS : ∀ M : Matrix I I ℂ, Mᴴ * M = 1 → ∀ v ∈ S, schur1 κ M *ᵥ v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  let S' : Submodule ℂ (GramSpace I κ) := S
  rcases gram_irreducible κ S' (fun M hM v hv => hS M hM v hv) with h | h
  · exact Or.inl ((Submodule.eq_bot_iff _).2 fun v hv => h v hv)
  · exact Or.inr (Submodule.eq_top_iff'.2 fun v => h v)

/-! ## The highest vector -/

/-- **One tableau has the weight of the partition**, for every numbering `e` of the rows. -/
theorem exists_highest_index (e : I ≃ Fin (Fintype.card I)) :
    ∃ i : Idx I κ, ∀ a, tableauWeight i () a = part I κ (e a) := by
  let n : Unit → Type := fun _ => I
  let E : ∀ τ : Unit, n τ ≃ Fin (rankAt n τ) := fun _ => e
  let v : Idx I κ → ℂ := weylEval n κ (permArray E)
  have hv : toPoly n κ v = weylKernel n κ (permArray E) := toPoly_weylEval _
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.eval (permArray E) (weylKernel n κ (permArray (R := ℂ) E)) = 1 :=
      eval_weylKernel_permArray E
    rw [← hv, h0, map_zero, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have key : ∀ x : I → ℂ, schur1 κ (diagonal x) *ᵥ v = (∏ a, x a ^ part I κ (e a)) • v := by
    intro x
    apply toPoly_injective (R := ℂ) (n := n) (κ := κ)
    have h1 := toPoly_schur (R := ℂ) (n := n) (n' := n) (κ := κ) FitsRanks.refl (fun _ => diagonal x) v
    have h2 := rowSubst_weylKernel_permArray (R := ℂ) (κ := κ) E (fun _ => diagonal x)
      (fun _ => by rw [diagonal_transpose]; exact blockTriangular_diagonal _)
    have h3 : detPow ℂ n (schurDetExp n n κ) = 1 := by
      rw [schurDetExp_self]; simp [detPow]
    rw [h3, mul_one, hv] at h1
    simp only [diagonal_transpose] at h1
    rw [show schur1 κ (diagonal x) = schur κ (fun _ : Unit => diagonal x) from rfl, h1, h2, map_smul, hv]
    congr 1
    simp [diagonal_apply_eq]
    rfl
  refine ⟨i, fun a => ?_⟩
  have h := congrFun (key fun b => if b = a then 2 else 1) i
  rw [schur1_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  have h' := mul_right_cancel₀ hi h
  simp only [ite_pow, one_pow, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h'
  have h2 : ((2 ^ tableauWeight i () a : ℕ) : ℂ) = ((2 ^ part I κ (e a) : ℕ) : ℂ) := by
    push_cast; exact h'
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h2)

instance : Nonempty (Idx I κ) := (exists_highest_index κ (Fintype.equivFin I)).nonempty

/-! ## Dominance -/

omit [Fintype I] in
theorem sum_initial {c : ℕ} [Fintype I] (e : I ≃ Fin c) (f : ℕ → ℕ) (r : ℕ) (hr : r ≤ c) :
    ∑ a with (e a : ℕ) < r, f (e a) = ∑ x ∈ Finset.range r, f x := by
  refine Finset.sum_bij' (fun a _ => (e a : ℕ))
    (fun x hx => e.symm ⟨x, lt_of_lt_of_le (Finset.mem_range.1 hx) hr⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_range.2 (Finset.mem_filter.1 ha).2
  · intro x hx; simp [Finset.mem_range.1 hx]
  · intro a ha; simp
  · intro x hx; simp
  · intro a ha; rfl

/-- **The weight of every tableau is dominated by the partition**, in partial sums along a numbering `e`. -/
theorem tableauWeight_dominated (e : I ≃ Fin (Fintype.card I)) (i : Idx I κ) (r : ℕ) (hr : r ≤ Fintype.card I) :
    ∑ a with (e a : ℕ) < r, tableauWeight i () a ≤ ∑ a with (e a : ℕ) < r, part I κ (e a) := by
  have h := (sum_tableauWeight_le i () (Finset.univ.filter fun a => (e a : ℕ) < r)).1
  have hc : (Finset.univ.filter fun a => (e a : ℕ) < r).card = r := by
    have := sum_initial e (fun _ => 1) r hr
    simpa using this
  rw [hc] at h
  rw [sum_initial e (part I κ) r hr]
  exact h

omit [Fintype I] in
/-- Dominance in partial sums implies: equal or smaller in the lexicographic order. -/
theorem lex_of_dominated {c : ℕ} [Fintype I] (e : I ≃ Fin c) (t l : I → ℕ)
    (h : ∀ r ≤ c, ∑ a with (e a : ℕ) < r, t a ≤ ∑ a with (e a : ℕ) < r, l a) :
    t = l ∨ ∃ a, t a < l a ∧ ∀ b, e b < e a → t b = l b := by
  by_cases htl : t = l
  · exact Or.inl htl
  right
  have hex : ∃ a, t a ≠ l a := by
    by_contra h0
    exact htl (funext fun a => not_not.1 fun ha => h0 ⟨a, ha⟩)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun a => t a ≠ l a) (fun a => (e a : ℕ))
    (by obtain ⟨a, ha⟩ := hex; exact ⟨a, by simp [ha]⟩)
  have ha' : t a ≠ l a := (Finset.mem_filter.1 ha).2
  have hlt : ∀ b, e b < e a → t b = l b := by
    intro b hb
    by_contra hne
    have := hmin b (by simp [hne])
    exact absurd (Fin.lt_def.1 hb) (not_lt.2 this)
  refine ⟨a, lt_of_le_of_ne ?_ ha', hlt⟩
  have hs : (Finset.univ.filter fun b => (e b : ℕ) < (e a : ℕ) + 1) =
      insert a (Finset.univ.filter fun b => (e b : ℕ) < (e a : ℕ)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hb
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (e.injective (Fin.val_injective h1))
    · rintro (rfl | h1)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h1
  have hna : a ∉ Finset.univ.filter fun b => (e b : ℕ) < (e a : ℕ) := by simp
  have h1 := h ((e a : ℕ) + 1) (e a).isLt
  rw [hs, Finset.sum_insert hna, Finset.sum_insert hna] at h1
  have h2 : ∑ b with (e b : ℕ) < (e a : ℕ), t b = ∑ b with (e b : ℕ) < (e a : ℕ), l b :=
    Finset.sum_congr rfl fun b hb => hlt b (Fin.lt_def.2 (Finset.mem_filter.1 hb).2)
  omega

/-! ## The determinant twist -/

/-- The Schur matrix twisted by a power of the determinant. -/
def weylMat (E : ℤ) (M : Matrix I I ℂ) : Matrix (Idx I κ) (Idx I κ) ℂ := M.det ^ E • schur1 κ M

theorem weylMat_one (E : ℤ) : weylMat κ E (1 : Matrix I I ℂ) = 1 := by
  rw [weylMat, det_one, _root_.one_zpow, one_smul, schur1_one]

theorem weylMat_mul (E : ℤ) (A B : Matrix I I ℂ) : weylMat κ E (A * B) = weylMat κ E A * weylMat κ E B := by
  rw [weylMat, weylMat, weylMat, det_mul, mul_zpow, schur1_mul, smul_mul_smul_comm]

theorem weylMat_diagonal (E : ℤ) (x : I → ℂ) :
    weylMat κ E (diagonal x) = diagonal fun i : Idx I κ => (∏ a, x a) ^ E * ∏ a, x a ^ tableauWeight i () a := by
  rw [weylMat, det_diagonal, schur1_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem continuous_weylMat (E : ℤ) {X : Type} [TopologicalSpace X] (f : X → Matrix I I ℂ) (hf : Continuous f)
    (hdet : ∀ x, (f x).det ≠ 0) : Continuous fun x => weylMat κ E (f x) :=
  (Continuous.zpow₀ hf.matrix_det E fun x => Or.inl (hdet x)).smul
    ((continuous_schur (κ := κ) (n := fun _ : Unit => I) (R := ℂ)).comp (continuous_pi fun _ => hf))

/-- **Irreducibility of the twisted Schur matrices** under the unitary matrices. -/
theorem weylMat_irreducible (E : ℤ) (S : Submodule ℂ (Idx I κ → ℂ))
    (hS : ∀ M : Matrix I I ℂ, Mᴴ * M = 1 → ∀ v ∈ S, weylMat κ E M *ᵥ v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  refine schur_irreducible κ S fun M hM v hv => ?_
  have hd : M.det ^ E ≠ 0 := zpow_ne_zero _ (det_ne_zero_of_left_inverse hM)
  have h := S.smul_mem (M.det ^ E)⁻¹ (hS M hM v hv)
  rwa [weylMat, smul_mulVec, smul_smul, inv_mul_cancel₀ hd, one_smul] at h

/-! ## Unit complex numbers -/

/-- An integer `d` with `u ^ d = 1` for all complex numbers `u` of absolute value `1` is zero. -/
theorem eq_zero_of_forall_unit_zpow (d : ℤ) (h : ∀ u : ℂ, star u * u = 1 → u ^ d = 1) : d = 0 := by
  by_contra hd
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 hd
  let θ : ℝ := Real.pi / d
  have hu : star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  have h1 := h _ hu
  rw [← Complex.exp_int_mul] at h1
  have h2 : (d : ℂ) * (θ * Complex.I) = Real.pi * Complex.I := by
    simp only [θ]; push_cast; field_simp
  rw [h2, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- Integers `d₁`, `d₂` with `u ^ d₁ = u ^ d₂` for all complex numbers `u` of absolute value `1` are equal. -/
theorem eq_of_forall_unit_zpow (d₁ d₂ : ℤ) (h : ∀ u : ℂ, star u * u = 1 → u ^ d₁ = u ^ d₂) : d₁ = d₂ := by
  refine sub_eq_zero.1 (eq_zero_of_forall_unit_zpow _ fun u hu => ?_)
  have hu0 : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  rw [zpow_sub₀ hu0, h u hu, div_self (zpow_ne_zero _ hu0)]

/-! ## Dominant integer sequences as partitions -/

/-- The column multiplicities of a sequence `F 0 ≥ F 1 ≥ … ≥ F (c - 1)` of integers. -/
def multOf (c : ℕ) (F : ℕ → ℤ) : Unit → ℕ → ℕ := fun _ h => if 0 < h ∧ h < c then (F (h - 1) - F h).toNat else 0

theorem sum_multOf (c : ℕ) (F : ℕ → ℤ) (hF : ∀ x, x + 1 < c → F (x + 1) ≤ F x) (d x : ℕ) (hx : x + d + 1 = c) :
    F x = F (c - 1) + ((∑ h ∈ Finset.Ioo x c, multOf c F () h : ℕ) : ℤ) := by
  induction d generalizing x with
  | zero =>
    have : Finset.Ioo x c = ∅ := by
      ext h; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    have h1 : c - 1 = x := by omega
    simp [this, h1]
  | succ d ih =>
    have h1 := ih (x + 1) (by omega)
    have h2 : Finset.Ioo x c = insert (x + 1) (Finset.Ioo (x + 1) c) := by
      ext h; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have h3 : x + 1 ∉ Finset.Ioo (x + 1) c := by simp
    have h4 : multOf c F () (x + 1) = (F x - F (x + 1)).toNat := by
      have hc : 0 < x + 1 ∧ x + 1 < c := ⟨by omega, by omega⟩
      simp [multOf, hc]
    have h5 := hF x (by omega)
    rw [h2, Finset.sum_insert h3, h4]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h1
    omega

end

end TheoryLayer.Proofs.HighestWeight
