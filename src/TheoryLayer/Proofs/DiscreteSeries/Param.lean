import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Psi

/-!
# The Harish-Chandra parameter of a lowest `K`-type (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. From the weight `μ = (a | b)` and the
shift `c = 2ρ_c` (`c_i = p + 1 − 2i` in the first block, `q + 1 − 2j` in the second), put `s = μ + c`. If the entries of
`s` differ pairwise by at least `2`, the doubled parameter `l = 2λ` is `l_r = 2 s_r − (n − 1) + 2 rank(r)`, where
`rank(r)` is the number of entries of `s` above `s_r`. Then:

* `l` has the order of `s`, and its gaps are at least those of `s` (`sub_le_param_sub`);
* `l` is a parameter in the sense of the compact edition (`hasGap_param`), with gap half the smallest gap of `s`
  between the blocks;
* its lowest `K`-type is `μ` (`lowestKType_param`).
-/

noncomputable section

open Finset

namespace TheoryLayer.Proofs.DiscreteSeries.Param

variable {n : Type} [Fintype n] (s : n → ℤ)

/-- The number of entries of `s` above `s r`. -/
def rank (r : n) : ℕ := #{j | s r < s j}

/-- **The doubled Harish-Chandra parameter** `l = 2λ`, `λ_r = s_r − (n + 1 − 2 position(r))/2`. -/
def param (r : n) : ℤ := 2 * s r - Fintype.card n + 1 + 2 * rank s r

variable {s}

/-- Entries of `s` strictly between two given ones, counted with gap `2`. -/
theorem card_between_le (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) {r r' : n} (h : s r < s r') :
    2 * (#{j | s r < s j ∧ s j ≤ s r'} : ℤ) ≤ s r' - s r := by
  set d := s r' - s r
  have hinj : Set.InjOn (fun j => (s j - s r) / 2) ({j | s r < s j ∧ s j ≤ s r'} : Finset n) := by
    intro i hi j hj hij
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi hj
    by_contra hne
    have h1 := hs i j hne
    have h2 := hs i r (fun e => by subst e; omega)
    have h3 := hs j r (fun e => by subst e; omega)
    simp only at hij
    rw [le_abs'] at h1 h2 h3
    omega
  have hmaps : Set.MapsTo (fun j => (s j - s r) / 2) ({j | s r < s j ∧ s j ≤ s r'} : Finset n)
      (Icc (1 : ℤ) (d / 2) : Finset ℤ) := by
    intro j hj
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hj
    have h2 := hs j r (fun e => by subst e; omega)
    simp only [coe_Icc, Set.mem_Icc]
    rw [le_abs'] at h2
    omega
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hc
  omega


omit [Fintype n] in
theorem injective_of_gap (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) : Function.Injective s := by
  intro i j h
  by_contra hne
  have := hs i j hne
  rw [h, sub_self, abs_zero] at this
  omega

theorem rank_sub {r r' : n} (h : s r < s r') :
    (rank s r : ℤ) - rank s r' = #{j | s r < s j ∧ s j ≤ s r'} := by
  have e := Finset.card_filter_add_card_filter_not (s := ({j | s r < s j} : Finset n))
    (fun j => s r' < s j)
  simp only [Finset.filter_filter] at e
  have e1 : (univ.filter fun j => s r < s j ∧ s r' < s j) = univ.filter fun j => s r' < s j :=
    Finset.filter_congr fun j _ => ⟨fun h' => h'.2, fun h' => ⟨h.trans h', h'⟩⟩
  have e2 : (univ.filter fun j => s r < s j ∧ ¬ s r' < s j) = univ.filter fun j => s r < s j ∧ s j ≤ s r' :=
    Finset.filter_congr fun j _ => by simp [not_lt]
  rw [e1, e2] at e
  unfold rank
  omega

theorem sub_le_param_sub (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) {r r' : n} (h : s r < s r') :
    s r' - s r ≤ param s r' - param s r := by
  have h1 := rank_sub h
  have h2 := card_between_le hs h
  unfold param
  omega

theorem param_lt_iff (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) {r r' : n} :
    param s r < param s r' ↔ s r < s r' := by
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h'' | h''
    · have := sub_le_param_sub hs h''
      omega
    · rw [injective_of_gap hs h''] at h
      exact lt_irrefl _ h
  · intro h
    have := sub_le_param_sub hs h
    omega

theorem param_injective (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) : Function.Injective (param s) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne ((injective_of_gap hs).ne hne) with h' | h'
  · have := (param_lt_iff hs).2 h'; omega
  · have := (param_lt_iff hs).2 h'; omega

theorem even_param (r : n) : Even (param s r + Fintype.card n - 1) :=
  ⟨s r + rank s r, by unfold param; ring⟩

theorem card_lt_add_card_gt (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) (r : n) :
    (#{j | s j < s r} : ℤ) + rank s r + 1 = Fintype.card n := by
  have e := Finset.card_filter_add_card_filter_not (s := (univ : Finset n)) (fun j => s j < s r)
  have e2 : (univ.filter fun j => ¬ s j < s r) = insert r (univ.filter fun j => s r < s j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
    constructor
    · intro hj
      rcases hj.lt_or_eq with hj | hj
      · exact Or.inr hj
      · exact Or.inl (injective_of_gap hs hj.symm)
    · rintro (rfl | hj)
      · exact le_rfl
      · exact hj.le
  rw [e2, Finset.card_insert_of_notMem (by simp)] at e
  unfold rank
  simp only [Finset.card_univ] at e
  omega

theorem twoRho_top_param (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) (r : n) :
    twoRho (param s) ⊤ r = Fintype.card n - 1 - 2 * rank s r := by
  unfold twoRho
  simp only [Pi.top_apply, Prop.top_eq_true, true_and, param_lt_iff hs]
  have := card_lt_add_card_gt hs r
  unfold rank at this ⊢
  omega

theorem paramAddRho_param (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) (r : n) : paramAddRho (param s) r = s r := by
  unfold paramAddRho
  rw [twoRho_top_param hs]
  unfold param
  omega

variable {ε : n → ℤˣ}

/-- **The lowest `K`-type of the parameter** is `s − c`, if `c_r` counts the entries of `s` in the block of `r` below
`s_r` minus those above it. -/
theorem lowestKType_param (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) (c : n → ℤ)
    (hc : ∀ r, (#{j | ε r = ε j ∧ s j < s r} : ℤ) - #{j | ε r = ε j ∧ s r < s j} = c r) :
    HCParam.lowestKType (ε := ε) (param s) = fun r => s r - c r := by
  funext r
  unfold HCParam.lowestKType
  rw [paramAddRho_param hs]
  unfold twoRho
  simp only [param_lt_iff hs]
  rw [hc]

theorem abs_sub_le_param (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) (i j : n) :
    |s i - s j| ≤ |param s i - param s j| := by
  rcases lt_trichotomy (s i) (s j) with h | h | h
  · have := sub_le_param_sub hs h
    rw [abs_of_neg (by omega), abs_of_neg (by omega)]
    omega
  · rw [injective_of_gap hs h]; simp
  · have := sub_le_param_sub hs h
    rw [abs_of_pos (by omega), abs_of_pos (by omega)]
    omega

/-- **The parameter has a gap**: half the smallest distance of entries of `s` in different blocks. -/
theorem hasGap_param (hs : ∀ i j, i ≠ j → 2 ≤ |s i - s j|) (G : ℤ)
    (hG : ∀ i j, ε i ≠ ε j → G ≤ |s i - s j|) : HCParam.HasGap (ε := ε) (param s) ((G : ℝ) / 2) where
  injective := param_injective hs
  parity := even_param
  gap i j h := by
    have h1 := (hG i j h).trans (abs_sub_le_param hs i j)
    have h2 : (2 : ℝ) * ((G : ℝ) / 2) = (G : ℝ) := by ring
    rw [h2]
    exact_mod_cast h1

end TheoryLayer.Proofs.DiscreteSeries.Param
