import Mathlib

/-!
# The staircase lemma: a two-variable interpolation identity with complementary supports

Untrusted proof code. Pure algebra (and one continuity argument), no dependence on the rest of the project.

**Data.** Finite index sets `I`, `J`; complex nodes `ξ⁻_i, ξ⁺_i` (`i ∈ I`), all `2|I|` of them distinct, and
`η⁺_j, η⁻_j` (`j ∈ J`), all `2|J|` of them distinct; real numbers `x_i`, `y_j` with `x_i ≠ y_j` for all `i, j`;
coefficients `w_ij`, `u_ij` with `w_ij = 0` whenever `y_j < x_i` and `u_ij = 0` whenever `x_i < y_j`.

**Statement** (`staircase`; `staircase_finset` for subsets of arbitrary index types; `staircase_module`,
`staircase_finset_module` for coefficients in a complex vector space). If for all complex `z`, `t`

`Σ w_ij Π_{i' ≠ i} (z − ξ⁻_i') Π_{j' ≠ j} (t − η⁺_j') = Σ u_ij Π_{i' ≠ i} (z − ξ⁺_i') Π_{j' ≠ j} (t − η⁻_j')`

(the sums over `i ∈ I`, `j ∈ J`), then all `w_ij` and all `u_ij` vanish.

**Proof.** Induction on `|I| + |J|` (`holds`); nothing to prove if `I` or `J` is empty. Otherwise take the largest of
the numbers `x_i`, `y_j`. Suppose it is `x_{i₀}` (the other case is the same statement with the two variables, and
`w` and `u`, exchanged: `Holds.swap`). The step is `Holds.of_erase`:

* `w_{i₀ j} = 0` for all `j`. So every term on the left contains the factor `z − ξ⁻_{i₀}`: the left side is
  `(z − ξ⁻_{i₀})` times the same expression over `I ∖ {i₀}`, with the same `w`.
* At `z = ξ⁻_{i₀}` the right side therefore vanishes for all `t`. The polynomials `Π_{j' ≠ j} (t − η⁻_j')` are
  linearly independent (evaluate at `t = η⁻_j`; `coeff_eq_zero_of_sum_punctured`), so for every `j`
  `Σ_i u_ij Π_{i' ≠ i} (ξ⁻_{i₀} − ξ⁺_i') = 0`. (∗)
* For numbers `a_i` and `c ≠ ξ⁺_i` (`i ≠ i₀`) there is the identity (`sum_punctured_eq_mul`, checked termwise)
  `Σ_i a_i Π_{i' ≠ i} (z − ξ⁺_i') = (z − c) Σ_{i ≠ i₀} a'_i Π_{i' ≠ i, i₀} (z − ξ⁺_i') + b Π_{i' ≠ i₀} (z − ξ⁺_i')`,
  where `a'_i = a_i (ξ⁺_i − ξ⁺_{i₀}) / (ξ⁺_i − c)` and `b = a_{i₀} + Σ_{i ≠ i₀} a_i (ξ⁺_{i₀} − c) / (ξ⁺_i − c)`.
  At `z = c` it shows that `b = 0` if the left side vanishes at `c`. By (∗) this applies to `a_i = u_ij`,
  `c = ξ⁻_{i₀}`: the right side is `(z − ξ⁻_{i₀})` times the same expression over `I ∖ {i₀}` with
  `u'_ij = u_ij (ξ⁺_i − ξ⁺_{i₀}) / (ξ⁺_i − ξ⁻_{i₀})`.
* Dividing by `z − ξ⁻_{i₀}`, the identity over `I ∖ {i₀}` for `w`, `u'` holds for `z ≠ ξ⁻_{i₀}`, hence for all `z`
  by continuity. `u'` vanishes where `u` does, so by induction `w_ij = 0` and `u'_ij = 0` for `i ≠ i₀`; then
  `u_ij = 0` for `i ≠ i₀`, and (∗) gives `u_{i₀ j} Π_{i' ≠ i₀} (ξ⁻_{i₀} − ξ⁺_i') = 0`, so `u_{i₀ j} = 0`.

The vector-valued statement follows by applying every linear functional.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Staircase

open Finset

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-! ### One variable: the punctured products -/

/-- The punctured product `Π_{i' ∈ S, i' ≠ i} (z − ξ_i')`. -/
def punctured (ξ : I → ℂ) (S : Finset I) (i : I) (z : ℂ) : ℂ := ∏ i' ∈ S.erase i, (z - ξ i')

/-- The punctured product for `i` vanishes at every other node. -/
theorem punctured_node_eq_zero (ξ : I → ℂ) {S : Finset I} {i i₀ : I} (hi₀ : i₀ ∈ S) (h : i₀ ≠ i) :
    punctured ξ S i (ξ i₀) = 0 :=
  prod_eq_zero (mem_erase.2 ⟨h, hi₀⟩) (sub_self _)

/-- The punctured product for `i` does not vanish away from the other nodes. -/
theorem punctured_ne_zero {ξ : I → ℂ} {S : Finset I} {i : I} {z : ℂ} (h : ∀ i' ∈ S, i' ≠ i → z ≠ ξ i') :
    punctured ξ S i z ≠ 0 :=
  prod_ne_zero_iff.2 fun i' hi' => sub_ne_zero.2 (h i' (mem_of_mem_erase hi') (ne_of_mem_erase hi'))

/-- Removing a node `i₀ ≠ i` removes the factor `z − ξ_{i₀}`. -/
theorem punctured_eq_mul_erase (ξ : I → ℂ) {S : Finset I} {i i₀ : I} (hi : i ∈ S.erase i₀) (hi₀ : i₀ ∈ S)
    (z : ℂ) : punctured ξ S i z = (z - ξ i₀) * punctured ξ (S.erase i₀) i z := by
  unfold punctured
  rw [erase_right_comm]
  exact (mul_prod_erase (S.erase i) (fun i' => z - ξ i') (mem_erase.2 ⟨(ne_of_mem_erase hi).symm, hi₀⟩)).symm

/-- `(z − ξ_i) Π_{i' ≠ i, i₀} (z − ξ_i') = Π_{i' ≠ i₀} (z − ξ_i')` for `i ≠ i₀`. -/
theorem mul_punctured_erase (ξ : I → ℂ) {S : Finset I} {i i₀ : I} (hi : i ∈ S.erase i₀) (z : ℂ) :
    (z - ξ i) * punctured ξ (S.erase i₀) i z = punctured ξ S i₀ z :=
  mul_prod_erase (S.erase i₀) (fun i' => z - ξ i') hi

/-- The punctured products at distinct nodes are linearly independent: evaluate at the nodes. -/
theorem coeff_eq_zero_of_sum_punctured {η : J → ℂ} (hη : Function.Injective η) {T : Finset J} {a : J → ℂ}
    (h : ∀ t, ∑ j ∈ T, a j * punctured η T j t = 0) : ∀ j ∈ T, a j = 0 := by
  intro j hj
  have h1 := h (η j)
  rw [sum_eq_single_of_mem j hj fun j' _ hj' => by rw [punctured_node_eq_zero η hj hj'.symm, mul_zero]] at h1
  exact (mul_eq_zero.1 h1).resolve_right (punctured_ne_zero fun j' _ hj' e => hj' (hη e).symm)

/-- Division by `z − c`: if `Σ_i a_i Π_{i' ≠ i} (z − ξ_i')` vanishes at `z = c`, where `c` is none of the nodes
`ξ_i`, `i ≠ i₀`, then it is `(z − c) Σ_{i ≠ i₀} a'_i Π_{i' ≠ i, i₀} (z − ξ_i')` with
`a'_i = a_i (ξ_i − ξ_{i₀}) / (ξ_i − c)`. -/
theorem sum_punctured_eq_mul {ξ : I → ℂ} {S : Finset I} {i₀ : I} (hi₀ : i₀ ∈ S) {c : ℂ}
    (hc : ∀ i ∈ S, i ≠ i₀ → c ≠ ξ i) {a : I → ℂ} (h : ∑ i ∈ S, a i * punctured ξ S i c = 0) (z : ℂ) :
    ∑ i ∈ S, a i * punctured ξ S i z =
      (z - c) * ∑ i ∈ S.erase i₀, a i * (ξ i - ξ i₀) / (ξ i - c) * punctured ξ (S.erase i₀) i z := by
  have key : ∀ z, ∑ i ∈ S, a i * punctured ξ S i z =
      (z - c) * ∑ i ∈ S.erase i₀, a i * (ξ i - ξ i₀) / (ξ i - c) * punctured ξ (S.erase i₀) i z
        + (a i₀ + ∑ i ∈ S.erase i₀, a i * (ξ i₀ - c) / (ξ i - c)) * punctured ξ S i₀ z := by
    intro z
    have hterm : ∀ i ∈ S.erase i₀, a i * punctured ξ S i z =
        (z - c) * (a i * (ξ i - ξ i₀) / (ξ i - c) * punctured ξ (S.erase i₀) i z)
          + a i * (ξ i₀ - c) / (ξ i - c) * punctured ξ S i₀ z := by
      intro i hi
      have hne : ξ i - c ≠ 0 := sub_ne_zero.2 (hc i (mem_of_mem_erase hi) (ne_of_mem_erase hi)).symm
      rw [punctured_eq_mul_erase ξ hi hi₀, ← mul_punctured_erase ξ hi]
      field_simp
      ring
    rw [← add_sum_erase S _ hi₀, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  have h0 : a i₀ + ∑ i ∈ S.erase i₀, a i * (ξ i₀ - c) / (ξ i - c) = 0 := by
    have h1 := key c
    rw [h, sub_self, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (punctured_ne_zero hc)
  rw [key z, h0, zero_mul, add_zero]

/-! ### Two variables -/

/-- The two-variable sum `Σ_{i ∈ S, j ∈ T} w_ij Π_{i' ≠ i} (z − ξ_i') Π_{j' ≠ j} (t − η_j')`. -/
def biSum (ξ : I → ℂ) (η : J → ℂ) (S : Finset I) (T : Finset J) (w : I → J → ℂ) (z t : ℂ) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ T, w i j * punctured ξ S i z * punctured η T j t

/-- Exchanging the two variables. -/
theorem biSum_swap (ξ : I → ℂ) (η : J → ℂ) (S : Finset I) (T : Finset J) (w : I → J → ℂ) (z t : ℂ) :
    biSum η ξ T S (fun j i => w i j) t z = biSum ξ η S T w z t := by
  unfold biSum
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _

/-- The two-variable sum as a combination of the punctured products in `t`. -/
theorem biSum_eq_sum_right (ξ : I → ℂ) (η : J → ℂ) (S : Finset I) (T : Finset J) (w : I → J → ℂ) (z t : ℂ) :
    biSum ξ η S T w z t = ∑ j ∈ T, (∑ i ∈ S, w i j * punctured ξ S i z) * punctured η T j t := by
  unfold biSum
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm

theorem continuous_biSum (ξ : I → ℂ) (η : J → ℂ) (S : Finset I) (T : Finset J) (w : I → J → ℂ) (t : ℂ) :
    Continuous fun z => biSum ξ η S T w z t := by
  unfold biSum punctured
  fun_prop

/-- The statement of the staircase lemma for the index sets `S`, `T`: an identity between the two-variable sums
of `w` (nodes `ξ⁻`, `η⁺`; `w_ij = 0` for `y_j < x_i`) and of `u` (nodes `ξ⁺`, `η⁻`; `u_ij = 0` for `x_i < y_j`)
forces `w = u = 0` on `S × T`. -/
def Holds (ξm ξp : I → ℂ) (ηp ηm : J → ℂ) (x : I → ℝ) (y : J → ℝ) (S : Finset I) (T : Finset J) : Prop :=
  ∀ w u : I → J → ℂ, (∀ i ∈ S, ∀ j ∈ T, y j < x i → w i j = 0) → (∀ i ∈ S, ∀ j ∈ T, x i < y j → u i j = 0) →
    (∀ z t, biSum ξm ηp S T w z t = biSum ξp ηm S T u z t) → ∀ i ∈ S, ∀ j ∈ T, w i j = 0 ∧ u i j = 0

/-- The statement is symmetric: exchange the two variables, and `w` with `u`. -/
theorem Holds.swap {ξm ξp : I → ℂ} {ηp ηm : J → ℂ} {x : I → ℝ} {y : J → ℝ} {S : Finset I} {T : Finset J}
    (h : Holds ηm ηp ξp ξm y x T S) : Holds ξm ξp ηp ηm x y S T := by
  intro w u hw hu hid i hi j hj
  have h1 := h (fun j i => u i j) (fun j i => w i j) (fun j hj i hi => hu i hi j hj) (fun j hj i hi => hw i hi j hj)
    (fun t z => by rw [biSum_swap ξp ηm S T u z t, biSum_swap ξm ηp S T w z t]; exact (hid z t).symm) j hj i hi
  exact ⟨h1.2, h1.1⟩

/-- The induction step: if `x_{i₀}` is larger than all `y_j`, `j ∈ T`, the statement for `S ∖ {i₀}`, `T` implies
the statement for `S`, `T`. -/
theorem Holds.of_erase {ξm ξp : I → ℂ} {ηp ηm : J → ℂ} {x : I → ℝ} {y : J → ℝ} {S : Finset I} {T : Finset J}
    (hξp : Function.Injective ξp) (hξ : ∀ i i', ξm i ≠ ξp i') (hηm : Function.Injective ηm)
    {i₀ : I} (hi₀ : i₀ ∈ S) (hmax : ∀ j ∈ T, y j < x i₀)
    (IH : Holds ξm ξp ηp ηm x y (S.erase i₀) T) : Holds ξm ξp ηp ηm x y S T := by
  intro w u hw hu hid
  have hw0 : ∀ j ∈ T, w i₀ j = 0 := fun j hj => hw i₀ hi₀ j hj (hmax j hj)
  -- the left side is divisible by `z − ξ⁻_{i₀}`
  have hL : ∀ z t, biSum ξm ηp S T w z t = (z - ξm i₀) * biSum ξm ηp (S.erase i₀) T w z t := by
    intro z t
    unfold biSum
    rw [← add_sum_erase S _ hi₀, sum_eq_zero fun j hj => by rw [hw0 j hj, zero_mul, zero_mul], zero_add, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [punctured_eq_mul_erase ξm hi hi₀]
    ring
  -- (∗): the coefficients of the right side at `z = ξ⁻_{i₀}` vanish
  have hstar : ∀ j ∈ T, ∑ i ∈ S, u i j * punctured ξp S i (ξm i₀) = 0 := by
    refine coeff_eq_zero_of_sum_punctured hηm (a := fun j => ∑ i ∈ S, u i j * punctured ξp S i (ξm i₀)) fun t => ?_
    rw [← biSum_eq_sum_right, ← hid, hL, sub_self, zero_mul]
  -- the right side is divisible by `z − ξ⁻_{i₀}`
  let u' : I → J → ℂ := fun i j => u i j * (ξp i - ξp i₀) / (ξp i - ξm i₀)
  have hR : ∀ z t, biSum ξp ηm S T u z t = (z - ξm i₀) * biSum ξp ηm (S.erase i₀) T u' z t := by
    intro z t
    rw [biSum_eq_sum_right, biSum_eq_sum_right, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_punctured_eq_mul hi₀ (fun i _ _ => hξ i₀ i) (hstar j hj) z]
    exact mul_assoc _ _ _
  -- the identity for `S ∖ {i₀}`: for `z ≠ ξ⁻_{i₀}` by division, then for all `z` by continuity
  have hred : ∀ z t, biSum ξm ηp (S.erase i₀) T w z t = biSum ξp ηm (S.erase i₀) T u' z t := by
    intro z t
    have hEq : Set.EqOn (fun z => biSum ξm ηp (S.erase i₀) T w z t)
        (fun z => biSum ξp ηm (S.erase i₀) T u' z t) {ξm i₀}ᶜ := by
      intro z hz
      have h1 := hid z t
      rw [hL, hR] at h1
      exact mul_left_cancel₀ (sub_ne_zero.2 hz) h1
    exact congrFun (Continuous.ext_on (dense_compl_singleton _) (continuous_biSum ξm ηp _ T w t)
      (continuous_biSum ξp ηm _ T u' t) hEq) z
  have hIH := IH w u' (fun i hi j hj h => hw i (mem_of_mem_erase hi) j hj h)
    (fun i hi j hj h => by simp only [u']; rw [hu i (mem_of_mem_erase hi) j hj h, zero_mul, zero_div]) hred
  -- `u_ij = 0` for `i ≠ i₀`
  have hu0 : ∀ i ∈ S.erase i₀, ∀ j ∈ T, u i j = 0 := by
    intro i hi j hj
    have h1 : u i j * (ξp i - ξp i₀) / (ξp i - ξm i₀) = 0 := (hIH i hi j hj).2
    have h2 : ξp i - ξp i₀ ≠ 0 := sub_ne_zero.2 fun e => ne_of_mem_erase hi (hξp e)
    have h3 : ξp i - ξm i₀ ≠ 0 := sub_ne_zero.2 (hξ i₀ i).symm
    rcases div_eq_zero_iff.1 h1 with h | h
    · exact (mul_eq_zero.1 h).resolve_right h2
    · exact absurd h h3
  intro i hi j hj
  by_cases hii : i = i₀
  · subst hii
    refine ⟨hw0 j hj, ?_⟩
    have h1 := hstar j hj
    rw [sum_eq_single_of_mem i hi fun i' hi' hne => by rw [hu0 i' (mem_erase.2 ⟨hne, hi'⟩) j hj, zero_mul]] at h1
    exact (mul_eq_zero.1 h1).resolve_right (punctured_ne_zero fun i' _ _ => hξ i i')
  · exact ⟨(hIH i (mem_erase.2 ⟨hii, hi⟩) j hj).1, hu0 i (mem_erase.2 ⟨hii, hi⟩) j hj⟩

/-- The staircase lemma for all finite index sets, by induction on `|S| + |T|`: remove the index with the largest
of the numbers `x_i`, `y_j`. -/
theorem holds {ξm ξp : I → ℂ} {ηp ηm : J → ℂ} {x : I → ℝ} {y : J → ℝ}
    (hξm : Function.Injective ξm) (hξp : Function.Injective ξp) (hξ : ∀ i i', ξm i ≠ ξp i')
    (hηp : Function.Injective ηp) (hηm : Function.Injective ηm) (hη : ∀ j j', ηp j ≠ ηm j')
    (hxy : ∀ i j, x i ≠ y j) (S : Finset I) (T : Finset J) : Holds ξm ξp ηp ηm x y S T := by
  generalize hN : S.card + T.card = N
  induction N using Nat.strong_induction_on generalizing S T with
  | _ N ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · intro w u _ _ _ i hi
      exact absurd hi (notMem_empty i)
    rcases T.eq_empty_or_nonempty with rfl | hT
    · intro w u _ _ _ i _ j hj
      exact absurd hj (notMem_empty j)
    obtain ⟨i₀, hi₀, hi₀max⟩ := S.exists_max_image x hS
    obtain ⟨j₀, hj₀, hj₀max⟩ := T.exists_max_image y hT
    rcases lt_or_gt_of_ne (hxy i₀ j₀) with h | h
    · -- the largest number is `y_{j₀}`
      refine Holds.swap (Holds.of_erase hηp (fun j j' => (hη j' j).symm) hξm hj₀
        (fun i hi => (hi₀max i hi).trans_lt h) (Holds.swap (ih _ ?_ S (T.erase j₀) rfl)))
      rw [← hN, card_erase_of_mem hj₀]
      have := card_pos.2 hT
      omega
    · -- the largest number is `x_{i₀}`
      refine Holds.of_erase hξp hξ hηm hi₀ (fun j hj => (hj₀max j hj).trans_lt h) (ih _ ?_ (S.erase i₀) T rfl)
      rw [← hN, card_erase_of_mem hi₀]
      have := card_pos.2 hS
      omega

/-! ### The staircase lemma -/

section Statements

variable {ξm ξp : I → ℂ} {ηp ηm : J → ℂ} {x : I → ℝ} {y : J → ℝ}

/-- **The staircase lemma** for finite subsets `S`, `T` of arbitrary index types. -/
theorem staircase_finset (hξm : Function.Injective ξm) (hξp : Function.Injective ξp) (hξ : ∀ i i', ξm i ≠ ξp i')
    (hηp : Function.Injective ηp) (hηm : Function.Injective ηm) (hη : ∀ j j', ηp j ≠ ηm j')
    (hxy : ∀ i j, x i ≠ y j) (S : Finset I) (T : Finset J) {w u : I → J → ℂ}
    (hw : ∀ i ∈ S, ∀ j ∈ T, y j < x i → w i j = 0) (hu : ∀ i ∈ S, ∀ j ∈ T, x i < y j → u i j = 0)
    (h : ∀ z t : ℂ,
      ∑ i ∈ S, ∑ j ∈ T, w i j * (∏ i' ∈ S.erase i, (z - ξm i')) * ∏ j' ∈ T.erase j, (t - ηp j') =
        ∑ i ∈ S, ∑ j ∈ T, u i j * (∏ i' ∈ S.erase i, (z - ξp i')) * ∏ j' ∈ T.erase j, (t - ηm j')) :
    ∀ i ∈ S, ∀ j ∈ T, w i j = 0 ∧ u i j = 0 :=
  holds hξm hξp hξ hηp hηm hη hxy S T w u hw hu h

/-- **The staircase lemma** for coefficients in a complex vector space and finite subsets `S`, `T` of arbitrary
index types: apply every linear functional. -/
theorem staircase_finset_module {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hξm : Function.Injective ξm) (hξp : Function.Injective ξp) (hξ : ∀ i i', ξm i ≠ ξp i')
    (hηp : Function.Injective ηp) (hηm : Function.Injective ηm) (hη : ∀ j j', ηp j ≠ ηm j')
    (hxy : ∀ i j, x i ≠ y j) (S : Finset I) (T : Finset J) {w u : I → J → V}
    (hw : ∀ i ∈ S, ∀ j ∈ T, y j < x i → w i j = 0) (hu : ∀ i ∈ S, ∀ j ∈ T, x i < y j → u i j = 0)
    (h : ∀ z t : ℂ,
      ∑ i ∈ S, ∑ j ∈ T, ((∏ i' ∈ S.erase i, (z - ξm i')) * ∏ j' ∈ T.erase j, (t - ηp j')) • w i j =
        ∑ i ∈ S, ∑ j ∈ T, ((∏ i' ∈ S.erase i, (z - ξp i')) * ∏ j' ∈ T.erase j, (t - ηm j')) • u i j) :
    ∀ i ∈ S, ∀ j ∈ T, w i j = 0 ∧ u i j = 0 := by
  have key : ∀ φ : Module.Dual ℂ V, ∀ i ∈ S, ∀ j ∈ T, φ (w i j) = 0 ∧ φ (u i j) = 0 := by
    intro φ
    refine staircase_finset hξm hξp hξ hηp hηm hη hxy S T (w := fun i j => φ (w i j)) (u := fun i j => φ (u i j))
      (fun i hi j hj hlt => by rw [hw i hi j hj hlt, map_zero])
      (fun i hi j hj hlt => by rw [hu i hi j hj hlt, map_zero]) fun z t => ?_
    have e : ∀ (ξ : I → ℂ) (η : J → ℂ) (v : I → J → V),
        ∑ i ∈ S, ∑ j ∈ T, φ (v i j) * (∏ i' ∈ S.erase i, (z - ξ i')) * ∏ j' ∈ T.erase j, (t - η j') =
          φ (∑ i ∈ S, ∑ j ∈ T, ((∏ i' ∈ S.erase i, (z - ξ i')) * ∏ j' ∈ T.erase j, (t - η j')) • v i j) := by
      intro ξ η v
      simp only [map_sum, map_smul, smul_eq_mul]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    exact (e ξm ηp w).trans ((congrArg φ (h z t)).trans (e ξp ηm u).symm)
  intro i hi j hj
  exact ⟨(Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => (key φ i hi j hj).1,
    (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => (key φ i hi j hj).2⟩

variable [Fintype I] [Fintype J]

/-- **The staircase lemma.** Let `ξ⁻_i, ξ⁺_i` be `2|I|` distinct complex numbers, `η⁺_j, η⁻_j` be `2|J|` distinct
complex numbers, and `x_i`, `y_j` real numbers with `x_i ≠ y_j`. If `w_ij = 0` whenever `y_j < x_i`, `u_ij = 0`
whenever `x_i < y_j`, and for all complex `z`, `t`
`Σ w_ij Π_{i' ≠ i} (z − ξ⁻_i') Π_{j' ≠ j} (t − η⁺_j') = Σ u_ij Π_{i' ≠ i} (z − ξ⁺_i') Π_{j' ≠ j} (t − η⁻_j')`
(sums over all `i`, `j`), then `w = 0` and `u = 0`. -/
theorem staircase (hξm : Function.Injective ξm) (hξp : Function.Injective ξp) (hξ : ∀ i i', ξm i ≠ ξp i')
    (hηp : Function.Injective ηp) (hηm : Function.Injective ηm) (hη : ∀ j j', ηp j ≠ ηm j')
    (hxy : ∀ i j, x i ≠ y j) {w u : I → J → ℂ}
    (hw : ∀ i j, y j < x i → w i j = 0) (hu : ∀ i j, x i < y j → u i j = 0)
    (h : ∀ z t : ℂ,
      ∑ i, ∑ j, w i j * (∏ i' ∈ univ.erase i, (z - ξm i')) * ∏ j' ∈ univ.erase j, (t - ηp j') =
        ∑ i, ∑ j, u i j * (∏ i' ∈ univ.erase i, (z - ξp i')) * ∏ j' ∈ univ.erase j, (t - ηm j')) :
    w = 0 ∧ u = 0 := by
  have h1 := staircase_finset hξm hξp hξ hηp hηm hη hxy univ univ (fun i _ j _ => hw i j) (fun i _ j _ => hu i j) h
  exact ⟨funext fun i => funext fun j => (h1 i (mem_univ i) j (mem_univ j)).1,
    funext fun i => funext fun j => (h1 i (mem_univ i) j (mem_univ j)).2⟩

/-- **The staircase lemma for coefficients in a complex vector space** `V`: the same statement with
`w_ij, u_ij ∈ V`. -/
theorem staircase_module {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hξm : Function.Injective ξm) (hξp : Function.Injective ξp) (hξ : ∀ i i', ξm i ≠ ξp i')
    (hηp : Function.Injective ηp) (hηm : Function.Injective ηm) (hη : ∀ j j', ηp j ≠ ηm j')
    (hxy : ∀ i j, x i ≠ y j) {w u : I → J → V}
    (hw : ∀ i j, y j < x i → w i j = 0) (hu : ∀ i j, x i < y j → u i j = 0)
    (h : ∀ z t : ℂ,
      ∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξm i')) * ∏ j' ∈ univ.erase j, (t - ηp j')) • w i j =
        ∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξp i')) * ∏ j' ∈ univ.erase j, (t - ηm j')) • u i j) :
    w = 0 ∧ u = 0 := by
  have h1 := staircase_finset_module hξm hξp hξ hηp hηm hη hxy univ univ (fun i _ j _ => hw i j)
    (fun i _ j _ => hu i j) h
  exact ⟨funext fun i => funext fun j => (h1 i (mem_univ i) j (mem_univ j)).1,
    funext fun i => funext fun j => (h1 i (mem_univ i) j (mem_univ j)).2⟩

end Statements

end TheoryLayer.Proofs.DiscreteSeries.Staircase
