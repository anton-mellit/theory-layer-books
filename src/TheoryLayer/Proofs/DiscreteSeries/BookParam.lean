import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Glue
import TheoryLayer.Proofs.DiscreteSeries.Param

/-!
# The Harish-Chandra parameter of `(a | b)`

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. On `n = {1, …, p + q}`:
`s = (x | y)` with `x_i = a_i + p + 1 − 2i`, `y_j = b_j + q + 1 − 2j` (`sval`), and `μ = (a | b)` (`muval`). For
dominant `a`, `b` with the gap condition with gap `g ≥ 2`, the entries of `s` differ pairwise by at least `2`
(`two_le_abs_sval`), and `c = s − μ` is the shift `2ρ_c` (`card_sub_card_eq`). So the parameter `l = param s` of
`TheoryLayer.Proofs.DiscreteSeries.Param` has lowest `K`-type `μ` and a gap `g/2`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.BookParam

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.HighestWeight (Index Weight IsDominant)
open TheoryLayer.DiscreteSeries (Idx rowX rowY HasGap)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields (Elem.ext')
open TheoryLayer.Proofs.DiscreteSeries.Glue
open Finset

set_option linter.unusedSectionVars false

/-! ## Counting in `{1, …, m}` -/

section Count

variable {N : NumberSystem} {m : N.Z} [Fintype (Index N m)]

/-- The positions above `i`. -/
theorem card_above (i : Index N m) :
    (#(univ.filter fun i' : Index N m => i.val < i'.val) : ℤ) = intEquiv N.Z m - intEquiv N.Z i.val := by
  let f : Index N m → ℤ := fun i => intEquiv N.Z i.val
  have hf : Function.Injective f := fun x y h => Elem.ext' ((intEquiv N.Z).injective h)
  have himg : (univ.filter fun i' : Index N m => i.val < i'.val).image f = Ioc (f i) (intEquiv N.Z m) := by
    ext z
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ioc]
    constructor
    · rintro ⟨i', hi', rfl⟩
      exact ⟨(map_lt_map_iff (intEquiv N.Z)).2 hi', (map_le_map_iff (intEquiv N.Z)).2 (mem_index i').2⟩
    · rintro ⟨h1, h2⟩
      have h4 : (intEquiv N.Z) 1 ≤ f i := (map_le_map_iff (intEquiv N.Z)).2 (mem_index i).1
      rw [map_one] at h4
      have h0 : 1 ≤ (intEquiv N.Z).symm z :=
        (map_le_map_iff (intEquiv N.Z)).1 (by rw [map_one, OrderRingIso.apply_symm_apply]; omega)
      have h5 : (intEquiv N.Z).symm z ≤ m :=
        (map_le_map_iff (intEquiv N.Z)).1 (by rw [OrderRingIso.apply_symm_apply]; exact h2)
      refine ⟨⟨(intEquiv N.Z).symm z, ⟨h0, h5⟩⟩, ?_, ?_⟩
      · show i.val < (intEquiv N.Z).symm z
        exact (map_lt_map_iff (intEquiv N.Z)).1 (by rw [OrderRingIso.apply_symm_apply]; exact h1)
      · exact (intEquiv N.Z).apply_symm_apply z
  rw [← card_image_of_injective _ hf, himg, Int.card_Ioc]
  have : intEquiv N.Z i.val ≤ intEquiv N.Z m := (map_le_map_iff (intEquiv N.Z)).2 (mem_index i).2
  simp only [f]
  omega

/-- The positions below `i`. -/
theorem card_below (i : Index N m) :
    (#(univ.filter fun i' : Index N m => i'.val < i.val) : ℤ) = intEquiv N.Z i.val - 1 := by
  let f : Index N m → ℤ := fun i => intEquiv N.Z i.val
  have hf : Function.Injective f := fun x y h => Elem.ext' ((intEquiv N.Z).injective h)
  have himg : (univ.filter fun i' : Index N m => i'.val < i.val).image f = Ico 1 (f i) := by
    ext z
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨i', hi', rfl⟩
      have h4 : (intEquiv N.Z) 1 ≤ f i' := (map_le_map_iff (intEquiv N.Z)).2 (mem_index i').1
      rw [map_one] at h4
      exact ⟨h4, (map_lt_map_iff (intEquiv N.Z)).2 hi'⟩
    · rintro ⟨h1, h2⟩
      have h6 : f i ≤ intEquiv N.Z m := (map_le_map_iff (intEquiv N.Z)).2 (mem_index i).2
      have h0 : 1 ≤ (intEquiv N.Z).symm z :=
        (map_le_map_iff (intEquiv N.Z)).1 (by rw [map_one, OrderRingIso.apply_symm_apply]; omega)
      have h5 : (intEquiv N.Z).symm z ≤ m :=
        (map_le_map_iff (intEquiv N.Z)).1 (by rw [OrderRingIso.apply_symm_apply]; omega)
      refine ⟨⟨(intEquiv N.Z).symm z, ⟨h0, h5⟩⟩, ?_, ?_⟩
      · show (intEquiv N.Z).symm z < i.val
        exact (map_lt_map_iff (intEquiv N.Z)).1 (by rw [OrderRingIso.apply_symm_apply]; exact h2)
      · exact (intEquiv N.Z).apply_symm_apply z
  rw [← card_image_of_injective _ hf, himg, Int.card_Ico]
  have h4 : (intEquiv N.Z) 1 ≤ f i := (map_le_map_iff (intEquiv N.Z)).2 (mem_index i).1
  rw [map_one] at h4
  simp only [f] at h4 ⊢
  omega

/-- The number of elements of `{1, …, m}`. -/
theorem card_index (hm : 0 ≤ m) : (Fintype.card (Index N m) : ℤ) = intEquiv N.Z m := by
  let f : Index N m → ℤ := fun i => intEquiv N.Z i.val
  have hf : Function.Injective f := fun x y h => Elem.ext' ((intEquiv N.Z).injective h)
  have himg : (univ : Finset (Index N m)).image f = Icc 1 (intEquiv N.Z m) := by
    ext z
    simp only [mem_image, mem_univ, true_and, mem_Icc]
    constructor
    · rintro ⟨i', rfl⟩
      have h4 : (intEquiv N.Z) 1 ≤ f i' := (map_le_map_iff (intEquiv N.Z)).2 (mem_index i').1
      rw [map_one] at h4
      exact ⟨h4, (map_le_map_iff (intEquiv N.Z)).2 (mem_index i').2⟩
    · rintro ⟨h1, h2⟩
      have h0 : 1 ≤ (intEquiv N.Z).symm z :=
        (map_le_map_iff (intEquiv N.Z)).1 (by rw [map_one, OrderRingIso.apply_symm_apply]; omega)
      have h5 : (intEquiv N.Z).symm z ≤ m :=
        (map_le_map_iff (intEquiv N.Z)).1 (by rw [OrderRingIso.apply_symm_apply]; omega)
      exact ⟨⟨(intEquiv N.Z).symm z, ⟨h0, h5⟩⟩, (intEquiv N.Z).apply_symm_apply z⟩
  rw [← Finset.card_univ, ← card_image_of_injective _ hf, himg, Int.card_Icc]
  have : (0 : ℤ) ≤ intEquiv N.Z m := by
    have := (map_le_map_iff (intEquiv N.Z)).2 hm; rwa [map_zero] at this
  omega

end Count


/-! ## The entries `s = (x | y)` -/

section Book

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q) (a : Weight N p) (b : Weight N q)

/-- `s = (x | y)`. -/
def sval (r : Idx N p q) : ℤ :=
  Sum.elim (fun i => intEquiv N.Z (rowX a i)) (fun j => intEquiv N.Z (rowY b j)) ((emb hp hq).symm r)

/-- `μ = (a | b)`. -/
def muval (r : Idx N p q) : ℤ :=
  Sum.elim (fun i => intEquiv N.Z (a i)) (fun j => intEquiv N.Z (b j)) ((emb hp hq).symm r)

@[simp] theorem sval_inl (i : Index N p) : sval hp hq a b (emb hp hq (Sum.inl i)) = intEquiv N.Z (rowX a i) := by
  simp [sval]

@[simp] theorem sval_inr (j : Index N q) : sval hp hq a b (emb hp hq (Sum.inr j)) = intEquiv N.Z (rowY b j) := by
  simp [sval]

@[simp] theorem muval_inl (i : Index N p) : muval hp hq a b (emb hp hq (Sum.inl i)) = intEquiv N.Z (a i) := by
  simp [muval]

@[simp] theorem muval_inr (j : Index N q) : muval hp hq a b (emb hp hq (Sum.inr j)) = intEquiv N.Z (b j) := by
  simp [muval]

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem rowX_eq (i : Index N p) :
    intEquiv N.Z (rowX a i) = intEquiv N.Z (a i) + intEquiv N.Z p + 1 - 2 * intEquiv N.Z i.val := by
  show intEquiv N.Z (a i + p + 1 - (i.val + i.val)) = _
  simp only [map_sub, map_add, map_one]
  ring

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem rowY_eq (j : Index N q) :
    intEquiv N.Z (rowY b j) = intEquiv N.Z (b j) + intEquiv N.Z q + 1 - 2 * intEquiv N.Z j.val := by
  show intEquiv N.Z (b j + q + 1 - (j.val + j.val)) = _
  simp only [map_sub, map_add, map_one]
  ring

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
/-- Within a block, `x` decreases with gaps at least `2`. -/
theorem rowX_sub {a : Weight N p} (ha : IsDominant a) {i i' : Index N p} (h : i.val < i'.val) :
    2 ≤ intEquiv N.Z (rowX a i) - intEquiv N.Z (rowX a i') := by
  rw [rowX_eq, rowX_eq]
  have h1 : intEquiv N.Z (a i') ≤ intEquiv N.Z (a i) := (map_le_map_iff (intEquiv N.Z)).2 (ha i i' h)
  have h2 : intEquiv N.Z i.val < intEquiv N.Z i'.val := (map_lt_map_iff (intEquiv N.Z)).2 h
  omega

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem rowY_sub {b : Weight N q} (hb : IsDominant b) {j j' : Index N q} (h : j.val < j'.val) :
    2 ≤ intEquiv N.Z (rowY b j) - intEquiv N.Z (rowY b j') := by
  rw [rowY_eq, rowY_eq]
  have h1 : intEquiv N.Z (b j') ≤ intEquiv N.Z (b j) := (map_le_map_iff (intEquiv N.Z)).2 (hb j j' h)
  have h2 : intEquiv N.Z j.val < intEquiv N.Z j'.val := (map_lt_map_iff (intEquiv N.Z)).2 h
  omega

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
/-- The gap condition, over `ℤ`. -/
theorem gap_int {g : N.Z} {a : Weight N p} {b : Weight N q} (hgap : HasGap g a b) (hg0 : 0 ≤ intEquiv N.Z g)
    (i : Index N p) (j : Index N q) :
    intEquiv N.Z g ≤ |intEquiv N.Z (rowX a i) - intEquiv N.Z (rowY b j)| := by
  rcases hgap i j with h | h
  · have := (map_le_map_iff (intEquiv N.Z)).2 ((le_def _ _).1 h)
    rw [TheoryLayer.Proofs.Numbers.add_def, map_add] at this
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  · have := (map_le_map_iff (intEquiv N.Z)).2 ((le_def _ _).1 h)
    rw [TheoryLayer.Proofs.Numbers.add_def, map_add] at this
    rw [abs_of_nonneg (by omega)]
    omega

theorem index_ne {i i' : Index N p} (h : i ≠ i') : i.val ≠ i'.val := fun e => h (Elem.ext' e)

theorem index_ne' {j j' : Index N q} (h : j ≠ j') : j.val ≠ j'.val := fun e => h (Elem.ext' e)

/-- **The entries of `s` differ pairwise by at least `2`.** -/
theorem two_le_abs_sval {g : N.Z} (ha : IsDominant a) (hb : IsDominant b) (hgap : HasGap g a b)
    (hg : 2 ≤ intEquiv N.Z g) (r r' : Idx N p q) (hne : r ≠ r') :
    2 ≤ |sval hp hq a b r - sval hp hq a b r'| := by
  obtain ⟨x, rfl⟩ := (emb hp hq).surjective r
  obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
  have hx : x ≠ x' := fun e => hne (e ▸ rfl)
  rcases x with i | j <;> rcases x' with i' | j'
  · simp only [sval_inl]
    have hii : i ≠ i' := fun e => hx (e ▸ rfl)
    rcases lt_or_gt_of_ne (index_ne hii) with h | h
    · have := rowX_sub ha h; rw [abs_of_nonneg (by omega)]; exact this
    · have := rowX_sub ha h; rw [abs_sub_comm, abs_of_nonneg (by omega)]; exact this
  · simp only [sval_inl, sval_inr]; exact hg.trans (gap_int hgap (by omega) i j')
  · simp only [sval_inl, sval_inr]; rw [abs_sub_comm]; exact hg.trans (gap_int hgap (by omega) i' j)
  · simp only [sval_inr]
    have hjj : j ≠ j' := fun e => hx (e ▸ rfl)
    rcases lt_or_gt_of_ne (index_ne' hjj) with h | h
    · have := rowY_sub hb h; rw [abs_of_nonneg (by omega)]; exact this
    · have := rowY_sub hb h; rw [abs_sub_comm, abs_of_nonneg (by omega)]; exact this

/-- **Entries of `s` in different blocks differ by at least the gap.** -/
theorem gap_le_abs_sval {g : N.Z} (hgap : HasGap g a b) (hg0 : 0 ≤ intEquiv N.Z g) (r r' : Idx N p q) (hne : sgn p q r ≠ sgn p q r') :
    intEquiv N.Z g ≤ |sval hp hq a b r - sval hp hq a b r'| := by
  obtain ⟨x, rfl⟩ := (emb hp hq).surjective r
  obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
  rcases x with i | j <;> rcases x' with i' | j'
  · exact absurd (by rw [sgn_inl, sgn_inl]) hne
  · simp only [sval_inl, sval_inr]; exact gap_int hgap hg0 i j'
  · simp only [sval_inl, sval_inr]; rw [abs_sub_comm]; exact gap_int hgap hg0 i' j
  · exact absurd (by rw [sgn_inr, sgn_inr]) hne

/-- The embedding of the first block. -/
def embL : Index N p ↪ Idx N p q := ⟨fun i => emb hp hq (Sum.inl i), fun _ _ h => Sum.inl_injective ((emb hp hq).injective h)⟩

/-- The embedding of the second block. -/
def embR : Index N q ↪ Idx N p q := ⟨fun j => emb hp hq (Sum.inr j), fun _ _ h => Sum.inr_injective ((emb hp hq).injective h)⟩

@[simp] theorem embL_apply (i : Index N p) : embL hp hq i = emb hp hq (Sum.inl i) := rfl

@[simp] theorem embR_apply (j : Index N q) : embR hp hq j = emb hp hq (Sum.inr j) := rfl

theorem lt_rowX_iff (ha : IsDominant a) (i i' : Index N p) :
    intEquiv N.Z (rowX a i') < intEquiv N.Z (rowX a i) ↔ i.val < i'.val := by
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h'' | h''
    · have := rowX_sub ha h''; omega
    · rw [Elem.ext' h''] at h; exact lt_irrefl _ h
  · intro h; have := rowX_sub ha h; omega

theorem lt_rowY_iff (hb : IsDominant b) (j j' : Index N q) :
    intEquiv N.Z (rowY b j') < intEquiv N.Z (rowY b j) ↔ j.val < j'.val := by
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h'' | h''
    · have := rowY_sub hb h''; omega
    · rw [Elem.ext' h''] at h; exact lt_irrefl _ h
  · intro h; have := rowY_sub hb h; omega

/-- **The shift `c = s − μ` counts the entries of `s` in the same block below minus those above.** -/
theorem card_sub_card (ha : IsDominant a) (hb : IsDominant b) (r : Idx N p q) :
    (#(univ.filter fun j => sgn p q r = sgn p q j ∧ sval hp hq a b j < sval hp hq a b r) : ℤ) -
      #(univ.filter fun j => sgn p q r = sgn p q j ∧ sval hp hq a b r < sval hp hq a b j) =
      sval hp hq a b r - muval hp hq a b r := by
  obtain ⟨x, rfl⟩ := (emb hp hq).surjective r
  rcases x with i | j
  · have e1 : (univ.filter fun j => sgn p q (emb hp hq (Sum.inl i)) = sgn p q j ∧
        sval hp hq a b j < sval hp hq a b (emb hp hq (Sum.inl i))) =
        (univ.filter fun i' : Index N p => i.val < i'.val).map (embL hp hq) := by
      ext r'
      obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
      rcases x' with i' | j'
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inl, sval_inl, embL_apply,
          EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, exists_eq_right]
        rw [lt_rowX_iff a ha]
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inl, sgn_inr, embL_apply, embR_apply,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, and_false, exists_false, iff_false, not_and]
        intro h; exact absurd h (by decide)
    have e2 : (univ.filter fun j => sgn p q (emb hp hq (Sum.inl i)) = sgn p q j ∧
        sval hp hq a b (emb hp hq (Sum.inl i)) < sval hp hq a b j) =
        (univ.filter fun i' : Index N p => i'.val < i.val).map (embL hp hq) := by
      ext r'
      obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
      rcases x' with i' | j'
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inl, sval_inl, embL_apply,
          EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, exists_eq_right]
        rw [lt_rowX_iff a ha]
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inl, sgn_inr, embL_apply, embR_apply,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, and_false, exists_false, iff_false, not_and]
        intro h; exact absurd h (by decide)
    rw [e1, e2, card_map, card_map, card_above, card_below, sval_inl, muval_inl, rowX_eq]
    ring
  · have e1 : (univ.filter fun j' => sgn p q (emb hp hq (Sum.inr j)) = sgn p q j' ∧
        sval hp hq a b j' < sval hp hq a b (emb hp hq (Sum.inr j))) =
        (univ.filter fun j' : Index N q => j.val < j'.val).map (embR hp hq) := by
      ext r'
      obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
      rcases x' with i' | j'
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inl, sgn_inr, embL_apply, embR_apply,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, and_false, exists_false, iff_false, not_and]
        intro h; exact absurd h (by decide)
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inr, sval_inr, embR_apply,
          EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, exists_eq_right]
        rw [lt_rowY_iff b hb]
    have e2 : (univ.filter fun j' => sgn p q (emb hp hq (Sum.inr j)) = sgn p q j' ∧
        sval hp hq a b (emb hp hq (Sum.inr j)) < sval hp hq a b j') =
        (univ.filter fun j' : Index N q => j'.val < j.val).map (embR hp hq) := by
      ext r'
      obtain ⟨x', rfl⟩ := (emb hp hq).surjective r'
      rcases x' with i' | j'
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inl, sgn_inr, embL_apply, embR_apply,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, and_false, exists_false, iff_false, not_and]
        intro h; exact absurd h (by decide)
      · simp only [mem_filter, mem_univ, true_and, mem_map, sgn_inr, sval_inr, embR_apply,
          EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, exists_eq_right]
        rw [lt_rowY_iff b hb]
    rw [e1, e2, card_map, card_map, card_above, card_below, sval_inr, muval_inr, rowY_eq]
    ring

omit [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] in
theorem largeGap_eq : intEquiv N.Z (TheoryLayer.DiscreteSeries.largeGap N p q) =
    16 * (intEquiv N.Z p + intEquiv N.Z q) ^ 2 := by
  show intEquiv N.Z ((1 + 1 + 1 + 1) * (1 + 1 + 1 + 1) * (p + q) * (p + q)) = _
  simp only [map_mul, map_add, map_one]
  ring

include hp hq in
theorem card_idx : (Fintype.card (Idx N p q) : ℤ) = intEquiv N.Z p + intEquiv N.Z q := by
  rw [card_index (m := Arithmetic.add p q) (by show (0 : N.Z) ≤ p + q; exact (add_pos hp hq).le)]
  exact map_add (intEquiv N.Z) p q

theorem hasGap_sval (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b) :
    HCParam.HasGap (ε := sgn p q) (Param.param (sval hp hq a b))
      (((16 * (intEquiv N.Z p + intEquiv N.Z q) ^ 2 : ℤ) : ℝ) / 2) := by
  have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp; rwa [map_zero] at this
  have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq; rwa [map_zero] at this
  have hg : 2 ≤ intEquiv N.Z (TheoryLayer.DiscreteSeries.largeGap N p q) := by rw [largeGap_eq]; nlinarith
  refine Param.hasGap_param (two_le_abs_sval hp hq a b ha hb hgap hg) _ (fun r r' h => ?_)
  rw [← largeGap_eq]
  exact gap_le_abs_sval hp hq a b hgap (by omega) r r' h

theorem lowestKType_sval (ha : IsDominant a) (hb : IsDominant b)
    (hgap : HasGap (TheoryLayer.DiscreteSeries.largeGap N p q) a b) :
    HCParam.lowestKType (ε := sgn p q) (Param.param (sval hp hq a b)) = muval hp hq a b := by
  have hP : 0 < intEquiv N.Z p := by have := (map_lt_map_iff (intEquiv N.Z)).2 hp; rwa [map_zero] at this
  have hQ : 0 < intEquiv N.Z q := by have := (map_lt_map_iff (intEquiv N.Z)).2 hq; rwa [map_zero] at this
  have hg : 2 ≤ intEquiv N.Z (TheoryLayer.DiscreteSeries.largeGap N p q) := by rw [largeGap_eq]; nlinarith
  rw [Param.lowestKType_param (two_le_abs_sval hp hq a b ha hb hgap hg) (fun r => sval hp hq a b r - muval hp hq a b r)
    (fun r => by convert card_sub_card hp hq a b ha hb r)]
  funext r
  ring

end Book

end TheoryLayer.Proofs.DiscreteSeries.BookParam
