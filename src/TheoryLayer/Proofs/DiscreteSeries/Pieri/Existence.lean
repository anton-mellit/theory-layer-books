import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Counting
import TheoryLayer.Proofs.DiscreteSeries.Pieri.SubBlock

/-!
# Every allowed Pieri component occurs

Untrusted proof code. Pure linear algebra.

Let `(M, E, v, a)` be a unitary highest weight module of `gl_p` (`IsUnitaryHW`), `𝔸 = (E_ij)`, `l_k = a_k − rank k`.
By `Spectrum.lean` the eigenvalues of `act 𝔸ᵀ` are among the `l_k + 1` with `IsPlus a k`, and the eigenvalues of
`act 𝔸` among the `l_i + p` with `IsMinus a i`. Here:

**Theorem (T8, `hasEigenvalue_plus`, `hasEigenvalue_minus`).** Every `l_k + 1` with `IsPlus a k` is an eigenvalue of
`act 𝔸ᵀ`, and every `l_i + p` with `IsMinus a i` is an eigenvalue of `act 𝔸`.

The proof is by strong induction on `p`, for all modules at once (`exists_eigen_aux`).

* Sub-blocks (`hasEigenvalue_plus_of_sub`, `hasEigenvalue_minus_of_sub`, using `SubBlock.lean`). If `k` is not the
  last row, the induction hypothesis for the rows `{y | y ≤ k}` gives the eigenvalue `l_k + 1`: `k` is the last row
  of the sub-block and has the same rank there. If `i` is not the first row, the induction hypothesis for the rows
  `{y | i ≤ y}` gives the eigenvalue `l_i + p`: in the sub-block `i` has rank `1` and the number of rows is
  `p − rank i + 1`.
* Combinatorics (`card_plus_eq_card_minus`, `sum_plus_sub_sum_minus`). Since `a` is weakly decreasing, a row `k`
  fails `IsPlus` exactly if `a` takes the same value on the previous row, and a row `i` fails `IsMinus` exactly if `a`
  takes the same value on the next row. So `k ↦ pred k` is a bijection from the rows failing `IsPlus` to the rows
  failing `IsMinus`, and `l_k + 1 = l_{pred k}`. Hence `#{IsPlus} = #{IsMinus}` and
  `Σ_{IsPlus} (l_k + 1) − Σ_{IsMinus} l_i = Σ_k (l_k + 1) − Σ_k l_k = p`.
* The remaining rows (`exists_of_almost`). Only the last row for `IsPlus` and the first row for `IsMinus` are left.
  The two spectra have the same number of elements (`card_eigs_eq`) and the two sets of allowed rows too, so either
  nothing is missing or exactly the last row `k₁` is missing on the plus side and the first row `i₁` on the minus
  side. In the second case the sum rule `sum_eigs` minus the combinatorial identity gives `l_{i₁} = l_{k₁} + 1`,
  that is `a_{i₁} − a_{k₁} = 2 − p`. If `p = 1` this says `0 = 1`; if `p ≥ 2` then `IsMinus a i₁` gives
  `a_{i₁} − a_{k₁} ≥ 1 > 2 − p`. Contradiction.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial
open scoped InnerProductSpace

section Combinatorics

variable {n : Type} [Fintype n] [LinearOrder n] {a : n → ℤ}

/-- For a weakly decreasing `a` the shifted weight `l` is strictly decreasing. -/
theorem ell_lt_ell (ha : ∀ i j : n, i ≤ j → a j ≤ a i) {i j : n} (hij : i < j) : ell a j < ell a i := by
  have h1 := ha i j hij.le
  have h2 : (rank i : ℤ) < rank j := by exact_mod_cast rank_lt_rank hij
  simp only [ell]
  omega

theorem ell_injective (ha : ∀ i j : n, i ≤ j → a j ≤ a i) : Function.Injective (ell a) := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (ell_lt_ell ha h).ne'
  · exact h
  · exact absurd hij (ell_lt_ell ha h).ne

/-- The predecessor map is a bijection from the rows failing `IsPlus` to the rows failing `IsMinus`, and
`l_k + 1 = l_{pred k}`. -/
theorem not_plus_not_minus (ha : ∀ i j : n, i ≤ j → a j ≤ a i) :
    (Finset.univ.filter fun k => ¬ IsPlus a k).card = (Finset.univ.filter fun i => ¬ IsMinus a i).card ∧
      ∑ k ∈ Finset.univ.filter (fun k => ¬ IsPlus a k), (ell a k + 1) =
        ∑ i ∈ Finset.univ.filter (fun i => ¬ IsMinus a i), ell a i := by
  let _ : LocallyFiniteOrder n := Fintype.toLocallyFiniteOrder
  let _ : SuccOrder n := LinearLocallyFiniteOrder.succOrder n
  let _ : PredOrder n := LinearLocallyFiniteOrder.predOrder n
  have hP : ∀ k, ¬ IsPlus a k → ¬ IsMin k ∧ a (Order.pred k) = a k := by
    intro k hk
    simp only [IsPlus, not_forall, not_lt] at hk
    obtain ⟨j, hjk, hj⟩ := hk
    have hmin : ¬ IsMin k := fun hm => hm.not_lt hjk
    exact ⟨hmin, le_antisymm ((ha _ _ (Order.le_pred_of_lt hjk)).trans hj) (ha _ _ (Order.pred_le k))⟩
  have hM : ∀ i, ¬ IsMinus a i → ¬ IsMax i ∧ a (Order.succ i) = a i := by
    intro i hi
    simp only [IsMinus, not_forall, not_lt] at hi
    obtain ⟨j, hij, hj⟩ := hi
    have hmax : ¬ IsMax i := fun hm => hm.not_lt hij
    exact ⟨hmax, le_antisymm (ha _ _ (Order.le_succ i)) (hj.trans (ha _ _ (Order.succ_le_of_lt hij)))⟩
  have hi : ∀ k ∈ Finset.univ.filter (fun k => ¬ IsPlus a k),
      Order.pred k ∈ Finset.univ.filter (fun i => ¬ IsMinus a i) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    obtain ⟨hmin, heq⟩ := hP k hk.2
    refine ⟨Finset.mem_univ _, fun hminus => ?_⟩
    have h1 := hminus k (Order.pred_lt_of_not_isMin hmin)
    omega
  have hj : ∀ i ∈ Finset.univ.filter (fun i => ¬ IsMinus a i),
      Order.succ i ∈ Finset.univ.filter (fun k => ¬ IsPlus a k) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hmax, heq⟩ := hM i hi.2
    refine ⟨Finset.mem_univ _, fun hplus => ?_⟩
    have h1 := hplus i (Order.lt_succ_of_not_isMax hmax)
    omega
  have hl : ∀ k ∈ Finset.univ.filter (fun k => ¬ IsPlus a k), Order.succ (Order.pred k) = k :=
    fun k hk => Order.succ_pred_of_not_isMin (hP k (Finset.mem_filter.1 hk).2).1
  have hr : ∀ i ∈ Finset.univ.filter (fun i => ¬ IsMinus a i), Order.pred (Order.succ i) = i :=
    fun i hi => Order.pred_succ_of_not_isMax (hM i (Finset.mem_filter.1 hi).2).1
  refine ⟨Finset.card_nbij' Order.pred Order.succ hi hj hl hr,
    Finset.sum_nbij' Order.pred Order.succ hi hj hl hr fun k hk => ?_⟩
  obtain ⟨hmin, heq⟩ := hP k (Finset.mem_filter.1 hk).2
  have hset : (Finset.univ.filter fun y => y ≤ Order.pred k) = Finset.univ.filter fun y => y < k := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Order.le_pred_iff_of_not_isMin hmin
  have hrank : rank (Order.pred k) + 1 = rank k := by
    rw [rank, hset, card_lt_add_one]
  have hrank' : (rank k : ℤ) = rank (Order.pred k) + 1 := by exact_mod_cast hrank.symm
  simp only [ell, heq]
  omega

/-- There are as many rows with `IsPlus` as rows with `IsMinus`. -/
theorem card_plus_eq_card_minus (ha : ∀ i j : n, i ≤ j → a j ≤ a i) :
    (Finset.univ.filter (IsPlus a)).card = (Finset.univ.filter (IsMinus a)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n)) (IsPlus a)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n)) (IsMinus a)
  have h3 := (not_plus_not_minus ha).1
  omega

/-- `Σ_{IsPlus} (l_k + 1) − Σ_{IsMinus} l_i = p`. -/
theorem sum_plus_sub_sum_minus (ha : ∀ i j : n, i ≤ j → a j ≤ a i) :
    ∑ k ∈ Finset.univ.filter (IsPlus a), (ell a k + 1) - ∑ i ∈ Finset.univ.filter (IsMinus a), ell a i =
      Fintype.card n := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n) (IsPlus a) (fun k => ell a k + 1)
  have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n) (IsMinus a) (fun k => ell a k)
  have h3 := (not_plus_not_minus ha).2
  have h4 : ∑ k : n, (ell a k + 1) = ∑ k : n, ell a k + Fintype.card n := by
    simp [Finset.sum_add_distrib]
  linarith

/-- In the sub-block of the rows `y ≤ k`, the row `k` has the same rank. -/
theorem rank_sub_le (k : n) : rank (⟨k, le_rfl⟩ : {y // y ≤ k}) = rank k := by
  have h1 : (Finset.univ.filter fun y : {y // y ≤ k} => y ≤ ⟨k, le_rfl⟩) = Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact y.2
  rw [rank, h1, Finset.card_univ, Fintype.card_subtype, rank]

/-- In the sub-block of the rows `i ≤ y`, the row `i` has rank `1`. -/
theorem rank_sub_ge (i : n) : rank (⟨i, le_rfl⟩ : {y // i ≤ y}) = 1 := by
  rw [rank, Finset.card_eq_one]
  refine ⟨⟨i, le_rfl⟩, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hy
    exact le_antisymm hy y.2
  · rintro rfl
    exact le_rfl

/-- The sub-block of the rows `i ≤ y` has `p − rank i + 1` rows. -/
theorem card_sub_ge (i : n) : Fintype.card {y // i ≤ y} + rank i = Fintype.card n + 1 := by
  rw [Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n)) (fun y => i ≤ y)
  have h2 : (Finset.univ.filter fun y => ¬ i ≤ y) = Finset.univ.filter fun y => y < i := by
    ext y
    simp
  have h3 := card_lt_add_one i
  rw [h2, Finset.card_univ] at h1
  omega

end Combinatorics

section Existence

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

omit [FiniteDimensional ℂ M] in
/-- The eigenvalue `l_k + 1` of the sub-block of the rows `y ≤ k` is an eigenvalue of `act 𝔸ᵀ`. -/
theorem hasEigenvalue_plus_of_sub (h : IsUnitaryHW E v a) (k : n)
    (hsub : (act (of (subE E v fun y => y ≤ k))ᵀ).HasEigenvalue
      ((ell (fun y : {y // y ≤ k} => a y.1) ⟨k, le_rfl⟩ : ℂ) + 1)) :
    (act (of E)ᵀ).HasEigenvalue ((ell a k : ℂ) + 1) := by
  have h1 := hasEigenvalue_act_transpose_of_sub E v (fun y => y ≤ k) (subMod_vanish_le h k) _ hsub
  have h2 : ell (fun y : {y // y ≤ k} => a y.1) ⟨k, le_rfl⟩ = ell a k := by
    simp only [ell, rank_sub_le]
  rwa [h2] at h1

omit [FiniteDimensional ℂ M] in
/-- The eigenvalue `l_i + p` of the sub-block of the rows `i ≤ y` is an eigenvalue of `act 𝔸`. -/
theorem hasEigenvalue_minus_of_sub (h : IsUnitaryHW E v a) (i : n)
    (hsub : (act (of (subE E v fun y => i ≤ y))).HasEigenvalue
      ((ell (fun y : {y // i ≤ y} => a y.1) ⟨i, le_rfl⟩ : ℂ) + Fintype.card {y // i ≤ y})) :
    (act (of E)).HasEigenvalue ((ell a i : ℂ) + Fintype.card n) := by
  have h1 := hasEigenvalue_act_of_sub E v (fun y => i ≤ y) (subMod_vanish_ge h i) _ hsub
  have h2 : ((ell (fun y : {y // i ≤ y} => a y.1) ⟨i, le_rfl⟩ : ℂ) + Fintype.card {y // i ≤ y}) =
      (ell a i : ℂ) + Fintype.card n := by
    have h3 : ((Fintype.card {y // i ≤ y} : ℂ) + rank i) = Fintype.card n + 1 := by
      exact_mod_cast card_sub_ge i
    simp only [ell, rank_sub_ge]
    push_cast
    linear_combination h3
  rwa [h2] at h1

/-- **The last step of the induction**: if all allowed rows except possibly the last one on the plus side and the
first one on the minus side give eigenvalues, then all allowed rows do. -/
theorem exists_of_almost (h : IsUnitaryHW E v a)
    (hplus : ∀ k, IsPlus a k → (∃ m, k < m) → (act (of E)ᵀ).HasEigenvalue ((ell a k : ℂ) + 1))
    (hminus : ∀ i, IsMinus a i → (∃ m, m < i) → (act (of E)).HasEigenvalue ((ell a i : ℂ) + Fintype.card n)) :
    (∀ k, IsPlus a k → (act (of E)ᵀ).HasEigenvalue ((ell a k : ℂ) + 1)) ∧
      (∀ i, IsMinus a i → (act (of E)).HasEigenvalue ((ell a i : ℂ) + Fintype.card n)) := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨fun k => isEmptyElim k, fun i => isEmptyElim i⟩
  let fp : n → ℂ := fun k => (ell a k : ℂ) + 1
  let fm : n → ℂ := fun i => (ell a i : ℂ) + Fintype.card n
  have ha : ∀ i j : n, i ≤ j → a j ≤ a i := fun i j hij => h.antitone hij
  have hfp : Function.Injective fp := fun i j hij => ell_injective ha (by simpa [fp] using hij)
  have hfm : Function.Injective fm := fun i j hij => ell_injective ha (by simpa [fm] using hij)
  let Ap : Finset n := Finset.univ.filter (IsPlus a)
  let Am : Finset n := Finset.univ.filter (IsMinus a)
  let Ip : Finset n := Ap.filter fun k => (act (of E)ᵀ).HasEigenvalue (fp k)
  let Im : Finset n := Am.filter fun i => (act (of E)).HasEigenvalue (fm i)
  have hSp : eigs (act (of E)ᵀ) = Ip.image fp := by
    ext z
    simp only [mem_eigs, Finset.mem_image, Ip, Ap, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      obtain ⟨k, hk, rfl⟩ := spectrum_plus h z hz
      exact ⟨k, ⟨hk, hz⟩, rfl⟩
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      exact hk
  have hSm : eigs (act (of E)) = Im.image fm := by
    ext z
    simp only [mem_eigs, Finset.mem_image, Im, Am, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := spectrum_minus h z hz
      exact ⟨i, ⟨hi, hz⟩, rfl⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact hi
  have hcard : Ip.card = Im.card := by
    have h1 := card_eigs_eq h
    rwa [hSp, hSm, Finset.card_image_of_injective _ hfp, Finset.card_image_of_injective _ hfm] at h1
  have hA : Ap.card = Am.card := card_plus_eq_card_minus ha
  have hIpA : Ip ⊆ Ap := Finset.filter_subset _ _
  have hImA : Im ⊆ Am := Finset.filter_subset _ _
  suffices hgoal : Ip = Ap ∧ Im = Am by
    refine ⟨fun k hk => ?_, fun i hi => ?_⟩
    · have h1 : k ∈ Ip := by
        rw [hgoal.1]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
      exact (Finset.mem_filter.1 h1).2
    · have h1 : i ∈ Im := by
        rw [hgoal.2]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      exact (Finset.mem_filter.1 h1).2
  by_contra hcon
  have hIp : Ip ≠ Ap := by
    intro heq
    refine hcon ⟨heq, Finset.eq_of_subset_of_card_le hImA ?_⟩
    rw [← hcard, heq, hA]
  have hIm : Im ≠ Am := by
    intro heq
    refine hcon ⟨Finset.eq_of_subset_of_card_le hIpA ?_, heq⟩
    rw [hcard, heq, hA]
  -- the missing rows
  obtain ⟨k₁, hk₁A, hk₁I⟩ : ∃ k ∈ Ap, k ∉ Ip := by
    by_contra hno
    push Not at hno
    exact hIp (Finset.Subset.antisymm hIpA hno)
  obtain ⟨i₁, hi₁A, hi₁I⟩ : ∃ i ∈ Am, i ∉ Im := by
    by_contra hno
    push Not at hno
    exact hIm (Finset.Subset.antisymm hImA hno)
  have hk₁ : IsPlus a k₁ := (Finset.mem_filter.1 hk₁A).2
  have hi₁ : IsMinus a i₁ := (Finset.mem_filter.1 hi₁A).2
  have hk₁max : ∀ m, m ≤ k₁ := by
    intro m
    by_contra hm
    exact hk₁I (Finset.mem_filter.2 ⟨hk₁A, hplus k₁ hk₁ ⟨m, not_le.1 hm⟩⟩)
  have hi₁min : ∀ m, i₁ ≤ m := by
    intro m
    by_contra hm
    exact hi₁I (Finset.mem_filter.2 ⟨hi₁A, hminus i₁ hi₁ ⟨m, not_le.1 hm⟩⟩)
  have hIpe : Ip = Ap.erase k₁ := by
    ext k
    rw [Finset.mem_erase]
    constructor
    · intro hk
      exact ⟨fun hkk => hk₁I (hkk ▸ hk), hIpA hk⟩
    · rintro ⟨hne, hk⟩
      exact Finset.mem_filter.2
        ⟨hk, hplus k (Finset.mem_filter.1 hk).2 ⟨k₁, lt_of_le_of_ne (hk₁max k) hne⟩⟩
  have hIme : Im = Am.erase i₁ := by
    ext i
    rw [Finset.mem_erase]
    constructor
    · intro hi
      exact ⟨fun hii => hi₁I (hii ▸ hi), hImA hi⟩
    · rintro ⟨hne, hi⟩
      exact Finset.mem_filter.2
        ⟨hi, hminus i (Finset.mem_filter.1 hi).2 ⟨i₁, lt_of_le_of_ne (hi₁min i) (Ne.symm hne)⟩⟩
  have hrk : rank k₁ = Fintype.card n := rank_eq_card hk₁max
  have hri : rank i₁ = 1 := rank_eq_one hi₁min
  -- the sum rule
  have hsum := sum_eigs h
  rw [hSp, hSm, Finset.sum_image (fun x _ y _ hxy => hfm hxy), Finset.sum_image (fun x _ y _ hxy => hfp hxy),
    Finset.card_image_of_injective _ hfm] at hsum
  have hsp : ∑ k ∈ Ip, fp k = ∑ k ∈ Ap, fp k - fp k₁ := by
    rw [hIpe, ← Finset.add_sum_erase Ap fp hk₁A]
    ring
  have hsm : ∑ i ∈ Im, fm i = ∑ i ∈ Am, fm i - fm i₁ := by
    rw [hIme, ← Finset.add_sum_erase Am fm hi₁A]
    ring
  have hcm : (Im.card : ℂ) = Am.card - 1 := by
    have h1 : Im.card + 1 = Am.card := by
      rw [hIme, Finset.card_erase_of_mem hi₁A]
      have h2 := Finset.card_pos.2 ⟨i₁, hi₁A⟩
      omega
    rw [← h1]
    push_cast
    ring
  have hcombC : ∑ k ∈ Ap, fp k - ∑ i ∈ Am, (ell a i : ℂ) = Fintype.card n := by
    have h1 := sum_plus_sub_sum_minus ha
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) h1
    simp only [fp, Ap, Am]
    push_cast at h2
    exact h2
  have hAm : ∑ i ∈ Am, fm i = ∑ i ∈ Am, (ell a i : ℂ) + Am.card * Fintype.card n := by
    simp [fm, Finset.sum_add_distrib]
  have hfin : (ell a i₁ : ℂ) = ell a k₁ + 1 := by
    rw [hsp, hsm, hcm, hAm] at hsum
    simp only [fp, fm] at hsum hcombC ⊢
    linear_combination -hsum - hcombC
  have hfinZ : ell a i₁ = ell a k₁ + 1 := by exact_mod_cast hfin
  simp only [ell, hrk, hri] at hfinZ
  rcases (hi₁min k₁).eq_or_lt with heq | hlt
  · have h1 : Fintype.card n = 1 := by rw [← hrk, ← heq, hri]
    rw [heq, h1] at hfinZ
    omega
  · have h1 := hi₁ k₁ hlt
    have h2 : 1 < Fintype.card n := by
      rw [← hrk, ← hri]
      exact rank_lt_rank hlt
    omega

end Existence

/-- **T8**, by strong induction on the number of rows. -/
theorem exists_eigen_aux (p : ℕ) : ∀ (n : Type) [Fintype n] [LinearOrder n] (M : Type) [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [FiniteDimensional ℂ M] (E : n → n → Module.End ℂ M) (v : M) (a : n → ℤ),
    Fintype.card n = p → IsUnitaryHW E v a →
      (∀ k, IsPlus a k → (act (of E)ᵀ).HasEigenvalue ((ell a k : ℂ) + 1)) ∧
        (∀ i, IsMinus a i → (act (of E)).HasEigenvalue ((ell a i : ℂ) + Fintype.card n)) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro n _ _ M _ _ _ E v a hp h
    refine exists_of_almost h (fun k hk hm => ?_) (fun i hi hm => ?_)
    · obtain ⟨m, hm⟩ := hm
      have hlt : Fintype.card {y // y ≤ k} < p := by
        rw [← hp]
        exact Fintype.card_subtype_lt (x := m) (not_le.2 hm)
      have hsub := (ih _ hlt {y // y ≤ k} (subMod E v fun y => y ≤ k) (subE E v fun y => y ≤ k)
        ⟨v, self_mem_subMod E v _⟩ (fun y => a y.1) rfl (h.subBlock _)).1 ⟨k, le_rfl⟩
        (fun j hj => hk j.1 hj)
      exact hasEigenvalue_plus_of_sub h k hsub
    · obtain ⟨m, hm⟩ := hm
      have hlt : Fintype.card {y // i ≤ y} < p := by
        rw [← hp]
        exact Fintype.card_subtype_lt (x := m) (not_le.2 hm)
      have hsub := (ih _ hlt {y // i ≤ y} (subMod E v fun y => i ≤ y) (subE E v fun y => i ≤ y)
        ⟨v, self_mem_subMod E v _⟩ (fun y => a y.1) rfl (h.subBlock _)).2 ⟨i, le_rfl⟩
        (fun j hj => hi j.1 hj)
      exact hasEigenvalue_minus_of_sub h i hsub

section Statements

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

/-- **T8.** For every row `k` with `IsPlus a k`, `l_k + 1` is an eigenvalue of `act 𝔸ᵀ`. -/
theorem hasEigenvalue_plus (h : IsUnitaryHW E v a) (k : n) (hk : IsPlus a k) :
    (act (of E)ᵀ).HasEigenvalue ((ell a k : ℂ) + 1) :=
  (exists_eigen_aux _ n M E v a rfl h).1 k hk

/-- **T8.** For every row `i` with `IsMinus a i`, `l_i + p` is an eigenvalue of `act 𝔸`. -/
theorem hasEigenvalue_minus (h : IsUnitaryHW E v a) (i : n) (hi : IsMinus a i) :
    (act (of E)).HasEigenvalue ((ell a i : ℂ) + Fintype.card n) :=
  (exists_eigen_aux _ n M E v a rfl h).2 i hi

end Statements

end TheoryLayer.Proofs.DiscreteSeries.Pieri
