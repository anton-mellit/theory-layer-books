import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge

/-!
# Blocks of equal rows of a dominant weight, and the gap condition

Untrusted proof code. Two parts: finite linearly ordered sets of rows (Mathlib and the folder `Pieri`), and the rows
`{1, …, n}` of the books `HighestWeight` and `DiscreteSeries`.

**Blocks.** Let `a` be a weakly decreasing function from a finite linearly ordered set of rows to `ℤ`. The rows with
the same value of `a` form a block of consecutive rows. `blockFirst a i` is the first row of the block of `i` (the
least `k` with `a k = a i`) and `blockLast a k` the last row of the block of `k`. The row `i` is the last row of its
block if and only if it may lose a box (`Pieri.IsMinus a i`), and the first row if and only if it may receive a box
(`Pieri.IsPlus a i`). So:

* `blockEquiv`: `i ↦ blockFirst a i` is a bijection from the rows with `IsMinus` onto the rows with `IsPlus`, with
  inverse `k ↦ blockLast a k`; `a` is constant on the blocks (`apply_blockEquiv`, `apply_blockEquiv_symm`).
* `ell_add_one_ne`: `l_k + 1 ≠ l_i` for every row `k` and every row `i` with `IsMinus a i`, where
  `l_k = a_k − rank k`. (For `k ≤ i`, `l_k ≥ l_i`; for `k > i`, `a_k < a_i` and `l_k ≤ l_i − 2`.)

**The gap condition** (Step 5). For weights `a`, `b` of the book with `|x_i − y_j| ≥ 2` for all rows `i`, `j`
(`HasGap (1 + 1) a b`, where `x_i = a_i + p + 1 − 2i`, `y_j = b_j + q + 1 − 2j`):

* `block_gap`: along a block, `x` moves in steps of `2`, so it cannot pass from one side of a number `Y` to the other
  side without meeting `Y` or `Y + 1`: if `|x_m − Y| ≥ 2` for all rows `m`, and `x_i < Y`, then `x_k < Y` for every
  row `k` of the block of `i`. (Otherwise the row with the number `⌊(a_i + c − Y)/2⌋` lies between `k` and `i`, so
  in the same block, and its `x` is `Y` or `Y + 1`.)
* `rowX_lt_rowY_of_block`: if `x_i < y_j`, then `x_k < y_l` for all `k` in the block of `i` and `l` in the block of
  `j`; `rowX_ne_rowY`: `x_i ≠ y_j`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.HighestWeight (Index Weight)
open TheoryLayer.DiscreteSeries (rowX rowY HasGap)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.PieriBridge
open TheoryLayer.Proofs.DiscreteSeries.Pieri (IsPlus IsMinus ell rank rank_lt_rank rank_le_rank)
open Finset

set_option linter.unusedSectionVars false

/-! ## Blocks -/

section Blocks

variable {n : Type} [Fintype n] [LinearOrder n] {a : n → ℤ}

/-- **The first row of the block of `i`**: the least row `k` with `a k = a i`. -/
def blockFirst (a : n → ℤ) (i : n) : n := (univ.filter fun k => a k = a i).min' ⟨i, by simp⟩

/-- **The last row of the block of `k`**: the greatest row `i` with `a i = a k`. -/
def blockLast (a : n → ℤ) (k : n) : n := (univ.filter fun i => a i = a k).max' ⟨k, by simp⟩

theorem apply_blockFirst (i : n) : a (blockFirst a i) = a i :=
  (mem_filter.1 (min'_mem (univ.filter fun k => a k = a i) ⟨i, by simp⟩)).2

theorem apply_blockLast (k : n) : a (blockLast a k) = a k :=
  (mem_filter.1 (max'_mem (univ.filter fun i => a i = a k) ⟨k, by simp⟩)).2

theorem blockFirst_le {i k : n} (h : a k = a i) : blockFirst a i ≤ k :=
  min'_le _ _ (by simp [h])

theorem le_blockLast {i k : n} (h : a i = a k) : i ≤ blockLast a k :=
  le_max' _ _ (by simp [h])

variable (ha : ∀ i j : n, i ≤ j → a j ≤ a i)

include ha in
/-- The first row of a block may receive a box. -/
theorem isPlus_blockFirst (i : n) : IsPlus a (blockFirst a i) := by
  intro j hj
  refine lt_of_le_of_ne (ha j _ hj.le) fun e => ?_
  exact absurd hj (not_lt.2 (blockFirst_le (e.symm.trans (apply_blockFirst i))))

include ha in
/-- The last row of a block may lose a box. -/
theorem isMinus_blockLast (k : n) : IsMinus a (blockLast a k) := by
  intro j hj
  refine lt_of_le_of_ne (ha _ j hj.le) fun e => ?_
  exact absurd hj (not_lt.2 (le_blockLast (e.trans (apply_blockLast k))))

/-- A row which may lose a box is the last row of its block. -/
theorem blockLast_blockFirst {i : n} (hi : IsMinus a i) : blockLast a (blockFirst a i) = i := by
  refine le_antisymm (max'_le _ _ _ fun m hm => ?_) (le_blockLast (apply_blockFirst i).symm)
  have hm' : a m = a i := ((mem_filter.1 hm).2).trans (apply_blockFirst i)
  by_contra h
  exact absurd hm' (hi m (not_le.1 h)).ne

/-- A row which may receive a box is the first row of its block. -/
theorem blockFirst_blockLast {k : n} (hk : IsPlus a k) : blockFirst a (blockLast a k) = k := by
  refine le_antisymm (blockFirst_le (apply_blockLast k).symm) (le_min' _ _ _ fun m hm => ?_)
  have hm' : a m = a k := ((mem_filter.1 hm).2).trans (apply_blockLast k)
  by_contra h
  exact absurd hm' (hk m (not_le.1 h)).ne'

/-- **The blocks**: the last rows of the blocks (the rows which may lose a box) correspond to the first rows of the
blocks (the rows which may receive a box). -/
def blockEquiv : {i // IsMinus a i} ≃ {k // IsPlus a k} where
  toFun i := ⟨blockFirst a i.1, isPlus_blockFirst ha i.1⟩
  invFun k := ⟨blockLast a k.1, isMinus_blockLast ha k.1⟩
  left_inv i := Subtype.ext (blockLast_blockFirst i.2)
  right_inv k := Subtype.ext (blockFirst_blockLast k.2)

theorem apply_blockEquiv (i : {i // IsMinus a i}) : a (blockEquiv ha i).1 = a i.1 :=
  apply_blockFirst i.1

theorem apply_blockEquiv_symm (k : {k // IsPlus a k}) : a ((blockEquiv ha).symm k).1 = a k.1 :=
  apply_blockLast k.1

include ha in
/-- `l_k + 1 ≠ l_i` if the row `i` may lose a box. -/
theorem ell_add_one_ne (k : n) {i : n} (hi : IsMinus a i) : ell a k + 1 ≠ ell a i := by
  simp only [ell]
  rcases le_or_gt k i with h | h
  · have h1 := ha k i h
    have h2 : (rank k : ℤ) ≤ rank i := by exact_mod_cast rank_le_rank h
    omega
  · have h1 := hi k h
    have h2 : (rank i : ℤ) < rank k := by exact_mod_cast rank_lt_rank h
    omega

end Blocks

/-! ## The gap condition -/

section Gap

variable {N : NumberSystem}

/-- **Along a block, `x` does not pass to the other side of `Y`.** Let `v` be weakly decreasing on the rows
`{1, …, n}` and `x_m = v_m + c − 2m`. If `|x_m − Y| ≥ 2` for all rows `m`, `v_k = v_i` and `x_i < Y`, then
`x_k < Y`. -/
theorem block_gap {n : N.Z} {v : Index N n → ℤ} (hv : ∀ i j : Index N n, i ≤ j → v j ≤ v i) (c Y : ℤ)
    (hgap : ∀ m : Index N n,
      v m + c - 2 * intEquiv N.Z m.val + 2 ≤ Y ∨ Y + 2 ≤ v m + c - 2 * intEquiv N.Z m.val)
    {i k : Index N n} (hik : v k = v i) (h : v i + c - 2 * intEquiv N.Z i.val < Y) :
    v k + c - 2 * intEquiv N.Z k.val < Y := by
  by_contra hk
  have hk' : Y + 2 ≤ v k + c - 2 * intEquiv N.Z k.val := by
    rcases hgap k with h1 | h1 <;> omega
  have hi' : v i + c - 2 * intEquiv N.Z i.val + 2 ≤ Y := by
    rcases hgap i with h1 | h1 <;> omega
  have hlo : intEquiv N.Z k.val ≤ (v i + c - Y) / 2 := by omega
  have hhi : (v i + c - Y) / 2 ≤ intEquiv N.Z i.val := by omega
  have e : intEquiv N.Z ((intEquiv N.Z).symm ((v i + c - Y) / 2)) = (v i + c - Y) / 2 :=
    OrderRingIso.apply_symm_apply _ _
  have h1 : k.val ≤ (intEquiv N.Z).symm ((v i + c - Y) / 2) :=
    (map_le_map_iff (intEquiv N.Z)).1 (by rw [e]; exact hlo)
  have h2 : (intEquiv N.Z).symm ((v i + c - Y) / 2) ≤ i.val :=
    (map_le_map_iff (intEquiv N.Z)).1 (by rw [e]; exact hhi)
  let m : Index N n := ⟨(intEquiv N.Z).symm ((v i + c - Y) / 2),
    show 1 ≤ (intEquiv N.Z).symm ((v i + c - Y) / 2) ∧ (intEquiv N.Z).symm ((v i + c - Y) / 2) ≤ n from
      ⟨(mem_index k).1.trans h1, h2.trans (mem_index i).2⟩⟩
  have hm : intEquiv N.Z m.val = (v i + c - Y) / 2 := e
  have hkm : k ≤ m := (index_le_iff' k m).2 (by rw [hm]; exact hlo)
  have hmi : m ≤ i := (index_le_iff' m i).2 (by rw [hm]; exact hhi)
  have hvm : v m = v i := le_antisymm ((hv k m hkm).trans hik.le) (hv m i hmi)
  rcases hgap m with h3 | h3 <;> rw [hvm, hm] at h3 <;> omega

variable {p q : N.Z} {a : Weight N p} {b : Weight N q}

/-- `x_i = a_i + p + 1 − 2i`, over `ℤ`. -/
theorem intEquiv_rowX' (a : Weight N p) (i : Index N p) :
    intEquiv N.Z (rowX a i) = wtZ a i + (intEquiv N.Z p + 1) - 2 * intEquiv N.Z i.val := by
  show intEquiv N.Z (a i + p + 1 - (i.val + i.val)) = _
  rw [map_sub, map_add, map_add, map_add, map_one, wtZ_apply]
  ring

/-- `y_j = b_j + q + 1 − 2j`, over `ℤ`. -/
theorem intEquiv_rowY' (b : Weight N q) (j : Index N q) :
    intEquiv N.Z (rowY b j) = wtZ b j + (intEquiv N.Z q + 1) - 2 * intEquiv N.Z j.val := by
  show intEquiv N.Z (b j + q + 1 - (j.val + j.val)) = _
  rw [map_sub, map_add, map_add, map_add, map_one, wtZ_apply]
  ring

/-- The gap condition with gap `2`, over `ℤ`. -/
theorem gap_two (hgap : HasGap (1 + 1) a b) (i : Index N p) (j : Index N q) :
    intEquiv N.Z (rowX a i) + 2 ≤ intEquiv N.Z (rowY b j) ∨
      intEquiv N.Z (rowY b j) + 2 ≤ intEquiv N.Z (rowX a i) := by
  rcases hgap i j with h | h
  · left
    have h1 := (map_le_map_iff (intEquiv N.Z)).2 ((le_def _ _).1 h)
    rw [TheoryLayer.Proofs.Numbers.add_def, map_add, map_add, map_one] at h1
    omega
  · right
    have h1 := (map_le_map_iff (intEquiv N.Z)).2 ((le_def _ _).1 h)
    rw [TheoryLayer.Proofs.Numbers.add_def, map_add, map_add, map_one] at h1
    omega

/-- `x_i ≠ y_j` under the gap condition. -/
theorem rowX_ne_rowY (hgap : HasGap (1 + 1) a b) (i : Index N p) (j : Index N q) : rowX a i ≠ rowY b j := by
  intro e
  have h := gap_two hgap i j
  rw [e] at h
  omega

/-- **Step 5, the gap condition on blocks**: if `x_i < y_j`, then `x_k < y_l` for every row `k` of the block of `i`
and every row `l` of the block of `j`. -/
theorem rowX_lt_rowY_of_block (ha : ∀ i j : Index N p, i ≤ j → wtZ a j ≤ wtZ a i)
    (hb : ∀ i j : Index N q, i ≤ j → wtZ b j ≤ wtZ b i) (hgap : HasGap (1 + 1) a b) {i k : Index N p}
    (hik : wtZ a k = wtZ a i) {j l : Index N q} (hjl : wtZ b l = wtZ b j) (h : rowX a i < rowY b j) :
    rowX a k < rowY b l := by
  have hg := gap_two hgap
  have h' : intEquiv N.Z (rowX a i) < intEquiv N.Z (rowY b j) := (map_lt_map_iff (intEquiv N.Z)).2 h
  refine (map_lt_map_iff (intEquiv N.Z)).1 ?_
  have hA : intEquiv N.Z (rowX a k) < intEquiv N.Z (rowY b j) := by
    have h1 := block_gap ha (intEquiv N.Z p + 1) (intEquiv N.Z (rowY b j))
      (fun m => by have h2 := hg m j; rw [intEquiv_rowX'] at h2; exact h2) hik
      (by rw [← intEquiv_rowX']; exact h')
    rw [intEquiv_rowX']
    exact h1
  by_contra hB
  have hB' : intEquiv N.Z (rowY b l) < intEquiv N.Z (rowX a k) := by
    rcases hg k l with h1 | h1 <;> omega
  have h1 := block_gap hb (intEquiv N.Z q + 1) (intEquiv N.Z (rowX a k))
    (fun m => by have h2 := hg k m; rw [intEquiv_rowY'] at h2; omega) hjl.symm
    (by rw [← intEquiv_rowY']; exact hB')
  rw [← intEquiv_rowY'] at h1
  omega

end Gap

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
