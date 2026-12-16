import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Crossing
import TheoryLayer.Proofs.HighestWeight.Weights

/-!
# Unitary highest weight modules of `gl_p`: uniqueness of the highest weight vector, Schur's lemma, the Casimir

Untrusted proof code. Pure linear algebra.

Let `n` be a finite linearly ordered set of rows, `p = |n|`, and `F_ab` (`a, b ∈ n`) a *gl-family* of endomorphisms
of a complex vector space: `[F_ab, F_cd] = δ_bc F_ad − δ_da F_cb` (`Crossing.IsGlFamily`). A *highest weight vector*
of weight `μ` is a vector `w` with `F_kk w = μ_k w` and `F_ij w = 0` for `i < j`.

General facts about gl-families (no inner product):

* `weight_sub_nat`: in a finite-dimensional space, `μ_i − μ_j` is a natural number for `i < j`. Indeed
  `F_ij, F_ji, F_ii − F_jj` is an `sl₂`-triple and `w` is a highest weight vector for it.
* `lowSpan_stable`: the span of the vectors `F_{i₁j₁} ⋯ F_{iₘjₘ} w` with lowering operators only (`iₖ > jₖ`) is
  stable under all `F_ab`: move `F_ab` to the right through the word with the commutation relations.
* `casimir_apply_of_hw`: `Σ_{a,b} F_ab F_ba w = cas(μ) w` with
  `cas(μ) = Σ_k μ_k² + Σ_k (p + 1 − 2 rank k) μ_k`, where `rank k = #{y | y ≤ k}`. Indeed
  `F_ab F_ba w` is `μ_a² w` for `a = b`, is `(μ_a − μ_b) w` for `a < b` (commute and use `F_ab w = 0`) and is `0` for
  `a > b`; and `Σ_{a<b} (μ_a − μ_b) = Σ_k (#{b > k} − #{b < k}) μ_k`.
* `exists_hw_vector`: a non-zero subspace of a finite-dimensional space stable under all `F_ab` contains a highest
  weight vector. The `F_kk` commute, so the subspace contains joint eigenvectors; `F_ij` (`i < j`) maps a joint
  eigenvector of weight `μ` to one of weight `μ + e_i − e_j`, which changes `Σ_k rank(k) μ_k` by
  `rank i − rank j < 0`; a joint eigenvector for which the real part of this number is minimal is killed by all
  `F_ij`, `i < j`.

A *unitary highest weight module* (`IsUnitaryHW E v a`) is a finite-dimensional complex inner product space `M`
with a gl-family `E` such that `E_ij* = E_ji`, and a non-zero highest weight vector `v` of integral weight `a`
which is cyclic: the only subspace containing `v` and stable under all `E_ij` is `M`. For such a module:

* `IsUnitaryHW.antitone` (T1): `a_j ≤ a_i` for `i ≤ j` (`weight_sub_nat`).
* `IsUnitaryHW.hw_unique` (T2): a vector `u` killed by all raising operators `E_ij`, `i < j`, is a multiple of `v`.
  Subtract from `u` its component along `v`; the difference `u'` is still killed by the raising operators and is
  orthogonal to `v`. It is orthogonal to every lowering word `E_ij z`, `i > j`, since `⟨u', E_ij z⟩ = ⟨E_ji u', z⟩ = 0`.
  The lowering words span `M` (`lowSpan_stable` and cyclicity), so `u' = 0`.
* `IsUnitaryHW.central_scalar` (T3): an endomorphism `T` commuting with all `E_ij` is a scalar: `T v` is killed by
  the raising operators, so `T v = c v`, and `ker (T − c)` is a stable subspace containing `v`.
  Hence the traces `tr φ(𝔸)`, `tr φ(𝔸ᵀ)` of polynomials in the matrix `𝔸 = (E_ij)` are scalars
  (`trace_aeval_scalar`, `trace_aeval_transpose_scalar`), and the Casimir `Σ_{a,b} E_ab E_ba` is the scalar `cas(a)`
  (`casimir_eq`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial
open scoped InnerProductSpace

section Rank

variable {n : Type} [Fintype n] [LinearOrder n]

/-- The rank of a row: `rank k = #{y | y ≤ k}`, so that the rows are numbered `1, …, p`. -/
def rank (k : n) : ℕ := (Finset.univ.filter fun y => y ≤ k).card

theorem rank_pos (k : n) : 1 ≤ rank k :=
  Finset.card_pos.2 ⟨k, by simp⟩

theorem rank_le_card (k : n) : rank k ≤ Fintype.card n :=
  Finset.card_le_univ _

theorem rank_lt_rank {i j : n} (hij : i < j) : rank i < rank j := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨j, by simp, by simpa using hij⟩)
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.trans hij.le

theorem rank_le_rank {i j : n} (hij : i ≤ j) : rank i ≤ rank j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (rank_lt_rank h).le

/-- The first row has rank `1`. -/
theorem rank_eq_one {i : n} (hi : ∀ m, i ≤ m) : rank i = 1 := by
  rw [rank, Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hy => le_antisymm hy (hi y), fun hy => hy ▸ le_rfl⟩

/-- The last row has rank `p`. -/
theorem rank_eq_card {k : n} (hk : ∀ m, m ≤ k) : rank k = Fintype.card n := by
  have h1 : (Finset.univ.filter fun y => y ≤ k) = Finset.univ := by
    ext y
    simpa using hk y
  rw [rank, h1, Finset.card_univ]

/-- `#{y | y < k} + 1 = rank k`. -/
theorem card_lt_add_one (k : n) : (Finset.univ.filter fun y => y < k).card + 1 = rank k := by
  have h : (Finset.univ.filter fun y => y ≤ k) = insert k (Finset.univ.filter fun y => y < k) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [rank, h, Finset.card_insert_of_notMem (by simp)]

/-- `#{y | k < y} + rank k = p`. -/
theorem card_gt_add_rank (k : n) : (Finset.univ.filter fun y => k < y).card + rank k = Fintype.card n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n)) (fun y => y ≤ k)
  have h2 : (Finset.univ.filter fun y => ¬ y ≤ k) = Finset.univ.filter fun y => k < y := by
    ext y
    simp
  rw [h2] at h
  rw [rank, add_comm, h, Finset.card_univ]

/-- The shifted weight `l_k = a_k − rank k`. -/
def ell (a : n → ℤ) (k : n) : ℤ := a k - rank k

/-- Row `k` may receive a box: `a_k < a_j` for all rows `j` above it. -/
def IsPlus (a : n → ℤ) (k : n) : Prop := ∀ j, j < k → a k < a j

/-- Row `i` may lose a box: `a_j < a_i` for all rows `j` below it. -/
def IsMinus (a : n → ℤ) (i : n) : Prop := ∀ j, i < j → a j < a i

instance (a : n → ℤ) : DecidablePred (IsPlus a) := fun k => by
  unfold IsPlus
  infer_instance

instance (a : n → ℤ) : DecidablePred (IsMinus a) := fun k => by
  unfold IsMinus
  infer_instance

/-- The value of the Casimir `Σ_{a,b} E_ab E_ba` on a highest weight vector of weight `μ`:
`cas μ = Σ_k μ_k² + Σ_k (p + 1 − 2 rank k) μ_k`. -/
def cas (μ : n → ℂ) : ℂ := ∑ k, μ k ^ 2 + ∑ k, ((Fintype.card n : ℂ) + 1 - 2 * rank k) * μ k

/-- `Σ_{a<b} (μ_a − μ_b) = Σ_k (p + 1 − 2 rank k) μ_k`. -/
theorem sum_lt_sub (μ : n → ℂ) :
    ∑ a, ∑ b, (if a < b then μ a - μ b else 0) = ∑ k, ((Fintype.card n : ℂ) + 1 - 2 * rank k) * μ k := by
  have h1 : ∀ a : n, ∑ b, (if a < b then μ a else 0) = ((Fintype.card n : ℂ) - rank a) * μ a := by
    intro a
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_gt_add_rank a
    rw [← this]
    push_cast
    ring
  have h2 : ∀ b : n, ∑ a, (if a < b then μ b else 0) = ((rank b : ℂ) - 1) * μ b := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_lt_add_one b
    rw [← this]
    push_cast
    ring
  have h3 : ∀ a b : n, (if a < b then μ a - μ b else 0) =
      (if a < b then μ a else 0) - (if a < b then μ b else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [h3, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => if a < b then μ b else 0)]
  simp only [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Rank

section GlFamily

variable {n : Type} [Fintype n] [LinearOrder n] {V : Type} [AddCommGroup V] [Module ℂ V]
  {F : n → n → Module.End ℂ V}

omit [Fintype n] in
/-- The commutation relations of a gl-family applied to a vector. -/
theorem comm_apply (hF : Crossing.IsGlFamily F) (a b c d : n) (x : V) :
    F a b (F c d x) = F c d (F a b x) +
      ((if b = c then F a d x else 0) - (if d = a then F c b x else 0)) := by
  have h := congrArg (fun T : Module.End ℂ V => T x) (hF a b c d)
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
  have h1 : (if b = c then F a d else 0) x = if b = c then F a d x else 0 := by
    split_ifs <;> simp
  have h2 : (if d = a then F c b else 0) x = if d = a then F c b x else 0 := by
    split_ifs <;> simp
  rw [h1, h2] at h
  rw [← h]
  abel

omit [Fintype n] in
/-- **Weights of a highest weight vector decrease by natural numbers.** If `F_ij w = 0`, `i ≠ j`, and `w ≠ 0` is an
eigenvector of `F_ii` and `F_jj` with eigenvalues `μ_i`, `μ_j`, then `μ_i − μ_j ∈ ℕ`. -/
theorem weight_sub_nat [FiniteDimensional ℂ V] (hF : Crossing.IsGlFamily F) {i j : n} (hij : i ≠ j) (w : V)
    (hw0 : w ≠ 0) (μi μj : ℂ) (hi : F i i w = μi • w) (hj : F j j w = μj • w) (hr : F i j w = 0) :
    ∃ m : ℕ, μi - μj = m := by
  refine HighestWeight.sl2_nat (F i j) (F j i) (F i i - F j j) ?_ ?_ w hw0 _ ?_ hr
  · have h := hF i j j i
    simpa using h
  · have h1 := hF i i j i
    have h2 := hF j j j i
    simp only [hij, ite_true, ite_false, zero_sub, sub_zero] at h1 h2
    rw [sub_mul, mul_sub, sub_sub_sub_comm, h1, h2]
    module
  · simp [hi, hj, sub_smul]

/-- The word `F_{i₁j₁} ⋯ F_{iₘjₘ} x`. -/
def word (F : n → n → Module.End ℂ V) (x : V) : List (n × n) → V
  | [] => x
  | p :: l => F p.1 p.2 (word F x l)

/-- The span of the lowering words (`iₖ > jₖ` for all letters) applied to `x`. -/
def lowSpan (F : n → n → Module.End ℂ V) (x : V) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ l : List (n × n), (∀ q ∈ l, q.2 < q.1) ∧ word F x l = y}

omit [Fintype n] in
theorem self_mem_lowSpan (x : V) : x ∈ lowSpan F x :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

omit [Fintype n] in
/-- **The span of the lowering words applied to a highest weight vector is stable under the family.** -/
theorem lowSpan_stable (hF : Crossing.IsGlFamily F) (x : V) (μ : n → ℂ) (hw : ∀ k, F k k x = μ k • x)
    (hr : ∀ i j, i < j → F i j x = 0) (a b : n) : ∀ y ∈ lowSpan F x, F a b y ∈ lowSpan F x := by
  have hlow : ∀ i j : n, j < i → ∀ y ∈ lowSpan F x, F i j y ∈ lowSpan F x := by
    intro i j hji y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      refine Submodule.subset_span ⟨(i, j) :: l, ?_, rfl⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hji
      · exact hl q hq
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul c y _ hy => simpa using Submodule.smul_mem _ c hy
  have hword : ∀ l : List (n × n), (∀ q ∈ l, q.2 < q.1) → ∀ a b : n, F a b (word F x l) ∈ lowSpan F x := by
    intro l
    induction l with
    | nil =>
      intro _ a b
      rcases lt_trichotomy a b with h | h | h
      · simp [word, hr a b h]
      · subst h
        simpa [word, hw a] using Submodule.smul_mem _ (μ a) (self_mem_lowSpan (F := F) x)
      · exact hlow a b h _ (self_mem_lowSpan x)
    | cons q l ih =>
      intro hl a b
      have hl' : ∀ q ∈ l, q.2 < q.1 := fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')
      have hq : q.2 < q.1 := hl q List.mem_cons_self
      have ih' := ih hl'
      show F a b (F q.1 q.2 (word F x l)) ∈ lowSpan F x
      rw [comm_apply hF]
      refine add_mem (hlow _ _ hq _ (ih' a b)) (sub_mem ?_ ?_)
      · split_ifs
        · exact ih' _ _
        · exact zero_mem _
      · split_ifs
        · exact ih' _ _
        · exact zero_mem _
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    exact hword l hl a b
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul c y _ hy => simpa using Submodule.smul_mem _ c hy

/-- **The Casimir on a highest weight vector**: `Σ_{a,b} F_ab F_ba w = cas(μ) w`. -/
theorem casimir_apply_of_hw (hF : Crossing.IsGlFamily F) (w : V) (μ : n → ℂ) (hw : ∀ k, F k k w = μ k • w)
    (hr : ∀ i j, i < j → F i j w = 0) : ∑ a, ∑ b, F a b (F b a w) = cas μ • w := by
  have key : ∀ a b : n, F a b (F b a w) =
      ((if a = b then μ a ^ 2 else 0) + (if a < b then μ a - μ b else 0)) • w := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [comm_apply hF, hr a b h]
      simp [h, h.ne, hw, sub_smul]
    · subst h
      simp [hw, smul_smul, pow_two]
    · rw [hr b a h]
      simp [h.ne', h.not_gt]
  simp only [key, ← Finset.sum_smul, Finset.sum_add_distrib]
  rw [sum_lt_sub]
  simp [cas]

/-- **Existence of highest weight vectors.** A non-zero subspace stable under a gl-family on a finite-dimensional
space contains a non-zero joint eigenvector of the `F_kk` killed by all `F_ij`, `i < j`. -/
theorem exists_hw_vector [FiniteDimensional ℂ V] (hF : Crossing.IsGlFamily F) (U : Submodule ℂ V) (hU : U ≠ ⊥)
    (hst : ∀ a b, ∀ x ∈ U, F a b x ∈ U) :
    ∃ w ∈ U, w ≠ 0 ∧ (∃ μ : n → ℂ, ∀ k, F k k w = μ k • w) ∧ ∀ i j, i < j → F i j w = 0 := by
  classical
  -- the weighted sum of the diagonal operators
  let H : Module.End ℂ V := ∑ k, (rank k : ℂ) • F k k
  let A : Set ℂ := {η | ∃ w ∈ U, w ≠ 0 ∧ ∃ μ : n → ℂ, (∀ k, F k k w = μ k • w) ∧ η = ∑ k, (rank k : ℂ) * μ k}
  have hH : ∀ (w : V) (μ : n → ℂ), (∀ k, F k k w = μ k • w) → H w = (∑ k, (rank k : ℂ) * μ k) • w := by
    intro w μ hμ
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, hμ, smul_smul, Finset.sum_smul]
  have hAfin : A.Finite := by
    refine (Module.End.finite_hasEigenvalue H).subset ?_
    rintro η ⟨w, _, hw0, μ, hμ, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (hH w μ hμ), hw0⟩
  have hAne : A.Nonempty := by
    have hcomm : ∀ j k : n, F j j * F k k = F k k * F j j := by
      intro j k
      have h := hF j j k k
      by_cases hjk : j = k
      · rw [hjk]
      · simpa [hjk, Ne.symm hjk, sub_eq_zero] using h
    obtain ⟨w, hwU, hw0, hw⟩ := HighestWeight.exists_common_eigenvector (fun k => F k k) hcomm Finset.univ U hU
      (fun k x hx => hst k k x hx)
    choose μ hμ using fun k => hw k (Finset.mem_univ k)
    exact ⟨_, w, hwU, hw0, μ, hμ, rfl⟩
  obtain ⟨η, ⟨w, hwU, hw0, μ, hμ, rfl⟩, hmin⟩ := Set.exists_min_image A Complex.re hAfin hAne
  refine ⟨w, hwU, hw0, ⟨μ, hμ⟩, fun i j hij => ?_⟩
  by_contra hne
  -- `F i j w` is a joint eigenvector of weight `μ + e_i − e_j`
  let μ' : n → ℂ := fun k => μ k + ((if k = i then 1 else 0) - (if k = j then 1 else 0))
  have hμ' : ∀ k, F k k (F i j w) = μ' k • F i j w := by
    intro k
    rw [comm_apply hF, hμ k, map_smul]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij.ne
    · subst hki
      simp [μ', hkj, Ne.symm hkj, add_smul]
    · subst hkj
      simp [μ', hki, add_smul, sub_eq_add_neg]
    · simp [μ', hki, hkj, Ne.symm hkj]
  have hmem : (∑ k, (rank k : ℂ) * μ' k) ∈ A := ⟨F i j w, hst i j w hwU, hne, μ', hμ', rfl⟩
  have h1 := hmin _ hmem
  have h2 : ∑ k, (rank k : ℂ) * μ' k = (∑ k, (rank k : ℂ) * μ k) + ((rank i : ℂ) - rank j) := by
    simp only [μ', mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h2, Complex.add_re] at h1
  have h3 : ((rank i : ℂ) - rank j).re = (rank i : ℝ) - rank j := by simp
  have h4 : (rank i : ℝ) < rank j := by exact_mod_cast rank_lt_rank hij
  linarith

end GlFamily

section Unitary

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M]

/-- **A finite-dimensional unitary highest weight module of `gl_p`**: a gl-family `E` with `E_ij* = E_ji` and a
non-zero cyclic highest weight vector `v` of integral weight `a`. -/
structure IsUnitaryHW (E : n → n → Module.End ℂ M) (v : M) (a : n → ℤ) : Prop where
  /-- `[E_ab, E_cd] = δ_bc E_ad − δ_da E_cb`. -/
  gl : Crossing.IsGlFamily E
  /-- `E_ij* = E_ji`. -/
  adj : ∀ (i j : n) (x y : M), ⟪E i j x, y⟫_ℂ = ⟪x, E j i y⟫_ℂ
  ne_zero : v ≠ 0
  /-- `v` has weight `a`. -/
  weight : ∀ k, E k k v = (a k : ℂ) • v
  /-- `v` is killed by the raising operators. -/
  raise : ∀ i j, i < j → E i j v = 0
  /-- `v` generates `M`. -/
  cyclic : ∀ W : Submodule ℂ M, v ∈ W → (∀ i j, ∀ x ∈ W, E i j x ∈ W) → W = ⊤

namespace IsUnitaryHW

variable {E : n → n → Module.End ℂ M} {v : M} {a : n → ℤ}

omit [Fintype n] in
/-- **T1.** The highest weight is dominant: `a_j ≤ a_i` for `i ≤ j`. -/
theorem antitone (h : IsUnitaryHW E v a) {i j : n} (hij : i ≤ j) : a j ≤ a i := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨m, hm⟩ := weight_sub_nat h.gl hlt.ne v h.ne_zero _ _ (h.weight i) (h.weight j) (h.raise i j hlt)
    have h1 : a i - a j = (m : ℤ) := by exact_mod_cast hm
    have h2 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    linarith

omit [Fintype n] [FiniteDimensional ℂ M] in
/-- The lowering words applied to `v` span `M`. -/
theorem lowSpan_eq_top (h : IsUnitaryHW E v a) : lowSpan E v = ⊤ :=
  h.cyclic _ (self_mem_lowSpan v)
    fun i j => lowSpan_stable h.gl v (fun k => (a k : ℂ)) h.weight h.raise i j

omit [Fintype n] [FiniteDimensional ℂ M] in
/-- **T2.** A vector killed by all raising operators is a multiple of the highest weight vector. -/
theorem hw_unique (h : IsUnitaryHW E v a) (u : M) (hu : ∀ i j, i < j → E i j u = 0) : ∃ c : ℂ, u = c • v := by
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.2 h.ne_zero
  let c : ℂ := ⟪v, u⟫_ℂ / ⟪v, v⟫_ℂ
  refine ⟨c, ?_⟩
  set u' : M := u - c • v with hu'
  have h1 : ⟪u', v⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm, hu', inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hvv, sub_self]
  have h2 : ∀ i j, i < j → E i j u' = 0 := by
    intro i j hij
    simp [hu', hu i j hij, h.raise i j hij]
  have h3 : lowSpan E v ≤ (ℂ ∙ u')ᗮ := by
    rw [lowSpan, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    cases l with
    | nil => exact h1
    | cons q l =>
      show ⟪u', E q.1 q.2 (word E v l)⟫_ℂ = 0
      rw [← h.adj, h2 _ _ (hl q List.mem_cons_self), inner_zero_left]
  have h4 : u' ∈ (ℂ ∙ u')ᗮ := h3 (by rw [h.lowSpan_eq_top]; exact Submodule.mem_top)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at h4
  exact sub_eq_zero.1 h4

omit [Fintype n] [FiniteDimensional ℂ M] in
/-- **T3 (Schur's lemma).** An endomorphism commuting with all `E_ij` is a scalar. -/
theorem central_scalar (h : IsUnitaryHW E v a) (T : Module.End ℂ M) (hT : ∀ i j, Commute T (E i j)) :
    ∃ c : ℂ, T = c • 1 := by
  obtain ⟨c, hc⟩ := h.hw_unique (T v) (fun i j hij => by
    have h1 := congrArg (fun S : Module.End ℂ M => S v) (hT i j).eq
    simp only [Module.End.mul_apply] at h1
    rw [← h1, h.raise i j hij, map_zero])
  refine ⟨c, ?_⟩
  have htop := h.cyclic (LinearMap.ker (T - c • 1)) (by simp [hc]) (fun i j x hx => by
    have h1 := congrArg (fun S : Module.End ℂ M => S x) (hT i j).eq
    simp only [Module.End.mul_apply] at h1
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hx ⊢
    rw [h1, ← map_smul, ← map_sub, hx, map_zero])
  rw [← sub_eq_zero]
  exact LinearMap.ker_eq_top.1 htop

omit [FiniteDimensional ℂ M] in
/-- The trace of a polynomial in `𝔸` is a scalar. -/
theorem trace_aeval_scalar (h : IsUnitaryHW E v a) (φ : ℂ[X]) : ∃ c : ℂ, trace (aeval (of E) φ) = c • 1 :=
  h.central_scalar _ fun i j => (Crossing.commute_trace_aeval h.gl φ i j).symm

omit [FiniteDimensional ℂ M] in
/-- The trace of a polynomial in `𝔸ᵀ` is a scalar. -/
theorem trace_aeval_transpose_scalar (h : IsUnitaryHW E v a) (φ : ℂ[X]) :
    ∃ c : ℂ, trace (aeval (of E)ᵀ φ) = c • 1 :=
  h.central_scalar _ fun i j => (Crossing.commute_trace_aeval_transpose h.gl φ i j).symm

omit [FiniteDimensional ℂ M] in
/-- **The Casimir** `Σ_{a,b} E_ab E_ba` is the scalar `cas(a)`. -/
theorem casimir_eq (h : IsUnitaryHW E v a) : ∑ i, ∑ j, E i j * E j i = cas (fun k => (a k : ℂ)) • 1 := by
  have h1 : ∑ i, ∑ j, E i j * E j i = trace (of E ^ 2) := by
    simp [Matrix.trace, pow_two, Matrix.mul_apply]
  obtain ⟨c, hc⟩ := h.central_scalar (∑ i, ∑ j, E i j * E j i) fun i j => by
    rw [h1]
    exact (Crossing.commute_trace_pow h.gl 2 i j).symm
  have h2 := congrArg (fun S : Module.End ℂ M => S v) hc
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply] at h2
  rw [casimir_apply_of_hw h.gl v _ h.weight h.raise] at h2
  have h3 : cas (fun k => (a k : ℂ)) = c := smul_left_injective ℂ h.ne_zero h2
  rw [hc, h3]

end IsUnitaryHW

end Unitary

end TheoryLayer.Proofs.DiscreteSeries.Pieri
