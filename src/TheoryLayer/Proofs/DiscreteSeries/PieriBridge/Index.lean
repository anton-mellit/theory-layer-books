import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.BookParam
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Module

/-!
# The index set `{1, …, n}` of the book as a set of rows

Untrusted proof code. The folder `Pieri` works with a finite linearly ordered set of rows and with weights
`n → ℤ`. For the book `HighestWeight` the rows are the index set `Index N n = {1, …, n}` of a number system `N`, and a
weight is a function to the integers `N.Z` of `N`.

* `indexLinearOrder` (a scoped instance): the order of `Index N n` by the value, `i ≤ j ↔ i.val ≤ j.val`
  (`index_le_iff`, `index_lt_iff`). Equality and the order are decided classically, as everywhere in the proofs
  which import the compact edition.
* `rank_index`: the rank `Pieri.rank i = #{y | y ≤ i}` of the row `i` is the integer `i.val`; so
  `Pieri.ell (wtZ a) i = a_i − i`.
* `wtZ a`: the weight `a` of the book as a function to `ℤ` (through `intEquiv N.Z`).
* `isDominant_iff`: `a` is dominant if and only if `wtZ a` is weakly decreasing.
* `wtZ_raise`, `wtZ_lower`: the weights `a ± e_i` of the book `DiscreteSeries`.
* `isDominant_raise`, `isDominant_lower`: for a dominant `a`, `a + e_i` is dominant if `Pieri.IsPlus (wtZ a) i` (the
  row `i` may receive a box), and `a − e_i` is dominant if `Pieri.IsMinus (wtZ a) i`.
* `intEquiv_rowX`: `x_i = a_i + p + 1 − 2i` of the book is `l_i + p + 1 − i` for `l_i = Pieri.ell (wtZ a) i`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.HighestWeight (Index Weight IsDominant)
open TheoryLayer.DiscreteSeries (raise lower rowX rowY)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields (Elem.ext')
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Pieri (rank card_lt_add_one ell IsPlus IsMinus)

variable {N : NumberSystem} {n : N.Z}

/-- **The order of the index set `{1, …, n}`**: by the value. -/
scoped instance indexLinearOrder : LinearOrder (Index N n) where
  le a b := intEquiv N.Z a.val ≤ intEquiv N.Z b.val
  lt a b := intEquiv N.Z a.val < intEquiv N.Z b.val
  le_refl a := le_refl _
  le_trans a b c := le_trans
  lt_iff_le_not_ge a b := lt_iff_le_not_ge
  le_antisymm a b h h' := Elem.ext' ((intEquiv N.Z).injective (le_antisymm h h'))
  le_total a b := le_total _ _
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

theorem index_le_iff' (i j : Index N n) : i ≤ j ↔ intEquiv N.Z i.val ≤ intEquiv N.Z j.val := Iff.rfl

theorem index_lt_iff' (i j : Index N n) : i < j ↔ intEquiv N.Z i.val < intEquiv N.Z j.val := Iff.rfl

theorem index_le_iff (i j : Index N n) : i ≤ j ↔ i.val ≤ j.val :=
  (index_le_iff' i j).trans (map_le_map_iff (intEquiv N.Z))

theorem index_lt_iff (i j : Index N n) : i < j ↔ i.val < j.val :=
  (index_lt_iff' i j).trans (map_lt_map_iff (intEquiv N.Z))

/-- **The weight `a` of the book as a function to `ℤ`.** -/
def wtZ (a : Weight N n) : Index N n → ℤ := fun i => intEquiv N.Z (a i)

theorem wtZ_apply (a : Weight N n) (i : Index N n) : wtZ a i = intEquiv N.Z (a i) := rfl

/-- The rows before `i`, counted with the order of the rows and with the order of the values. -/
theorem card_filter_lt [Fintype (Index N n)] (i : Index N n) (d1 : DecidablePred fun y : Index N n => y < i)
    (d2 : DecidablePred fun i' : Index N n => i'.val < i.val) :
    (@Finset.filter _ (fun y : Index N n => y < i) d1 Finset.univ).card =
      (@Finset.filter _ (fun i' : Index N n => i'.val < i.val) d2 Finset.univ).card := by
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact index_lt_iff y i

/-- **The rank of the row `i` is `i`.** -/
theorem rank_index [TheoryLayer.Sets.Finite (Index N n)] (i : Index N n) : (rank i : ℤ) = intEquiv N.Z i.val := by
  have h2 := BookParam.card_below i
  rw [eq_sub_iff_add_eq] at h2
  rw [← card_lt_add_one i, ← h2]
  push_cast
  exact congrArg (fun m : ℕ => (m : ℤ) + 1) (card_filter_lt i _ _)

/-- The shifted weight `l_i = a_i − i`. -/
theorem ell_wtZ [TheoryLayer.Sets.Finite (Index N n)] (a : Weight N n) (i : Index N n) :
    ell (wtZ a) i = intEquiv N.Z (a i) - intEquiv N.Z i.val := by
  rw [ell, rank_index, wtZ_apply]

/-- **A weight of the book is dominant if and only if it is weakly decreasing as a function to `ℤ`.** -/
theorem isDominant_iff (a : Weight N n) : IsDominant a ↔ ∀ i j : Index N n, i ≤ j → wtZ a j ≤ wtZ a i := by
  constructor
  · intro h i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (map_le_map_iff (intEquiv N.Z)).2 (h i j ((index_lt_iff i j).1 hlt))
  · intro h i j hij
    exact (map_le_map_iff (intEquiv N.Z)).1 (h i j ((index_lt_iff i j).2 hij).le)

theorem wtZ_raise (a : Weight N n) (i k : Index N n) :
    wtZ (raise a i) k = wtZ a k + if k = i then 1 else 0 := by
  by_cases h : k = i
  · have e : raise a i k = a k + 1 := by
      show (if k = i then a k + 1 else a k) = a k + 1
      exact ite_eq_left h
    rw [wtZ_apply, e, map_add, map_one, ite_eq_left h]
    rfl
  · have e : raise a i k = a k := by
      show (if k = i then a k + 1 else a k) = a k
      exact ite_eq_right h
    rw [wtZ_apply, e, ite_eq_right h, add_zero]
    rfl

theorem wtZ_lower (a : Weight N n) (i k : Index N n) :
    wtZ (lower a i) k = wtZ a k - if k = i then 1 else 0 := by
  by_cases h : k = i
  · have e : lower a i k = a k - 1 := by
      show (if k = i then a k - 1 else a k) = a k - 1
      exact ite_eq_left h
    rw [wtZ_apply, e, map_sub, map_one, ite_eq_left h]
    rfl
  · have e : lower a i k = a k := by
      show (if k = i then a k - 1 else a k) = a k
      exact ite_eq_right h
    rw [wtZ_apply, e, ite_eq_right h, sub_zero]
    rfl

/-- **`a + e_i` is dominant** if `a` is dominant and the row `i` may receive a box. -/
theorem isDominant_raise {a : Weight N n} (ha : IsDominant a) {i : Index N n} (hi : IsPlus (wtZ a) i) :
    IsDominant (raise a i) := by
  rw [isDominant_iff] at ha ⊢
  intro k l hkl
  rw [wtZ_raise, wtZ_raise]
  have h1 := ha k l hkl
  by_cases hl : l = i
  · subst hl
    by_cases hk : k = l
    · subst hk
      simp
    · have h2 := hi k (lt_of_le_of_ne hkl hk)
      rw [ite_eq_left rfl, ite_eq_right hk]
      omega
  · rw [ite_eq_right hl]
    split_ifs <;> omega

/-- **`a − e_i` is dominant** if `a` is dominant and the row `i` may lose a box. -/
theorem isDominant_lower {a : Weight N n} (ha : IsDominant a) {i : Index N n} (hi : IsMinus (wtZ a) i) :
    IsDominant (lower a i) := by
  rw [isDominant_iff] at ha ⊢
  intro k l hkl
  rw [wtZ_lower, wtZ_lower]
  have h1 := ha k l hkl
  by_cases hk : k = i
  · subst hk
    by_cases hl : l = k
    · subst hl
      simp
    · have h2 := hi l (lt_of_le_of_ne hkl (Ne.symm hl))
      rw [ite_eq_left rfl, ite_eq_right hl]
      omega
  · rw [ite_eq_right hk]
    split_ifs <;> omega

/-- `x_i = a_i + p + 1 − 2i` of the book `DiscreteSeries`, in terms of `l_i = a_i − i`: `x_i = l_i + p + 1 − i`. -/
theorem intEquiv_rowX [TheoryLayer.Sets.Finite (Index N n)] (a : Weight N n) (i : Index N n) :
    intEquiv N.Z (rowX a i) = ell (wtZ a) i + intEquiv N.Z n + 1 - intEquiv N.Z i.val := by
  rw [ell_wtZ]
  show intEquiv N.Z (a i + n + 1 - (i.val + i.val)) = _
  rw [map_sub, map_add, map_add, map_add, map_one]
  ring

/-- `y_j = b_j + q + 1 − 2j` of the book `DiscreteSeries`, in terms of `l_j = b_j − j`: `y_j = l_j + q + 1 − j`. -/
theorem intEquiv_rowY [TheoryLayer.Sets.Finite (Index N n)] (b : Weight N n) (j : Index N n) :
    intEquiv N.Z (rowY b j) = ell (wtZ b) j + intEquiv N.Z n + 1 - intEquiv N.Z j.val := by
  rw [ell_wtZ]
  show intEquiv N.Z (b j + n + 1 - (j.val + j.val)) = _
  rw [map_sub, map_add, map_add, map_add, map_one]
  ring

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
