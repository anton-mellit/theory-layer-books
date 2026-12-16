import Mathlib
import TheoryLayer.Proofs.LieAlgebra.Representation

/-!
# Right derivatives on a closed group of matrices (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.FunctionsOnGroups.Bracket`. It uses only Mathlib and the
helpers on the exponential of matrices.

Let `S` be a closed set of complex matrices which contains `1` and is closed under products (`IsClosedMonoid`), and
let `L` be its Lie algebra: the matrices `X` with `exp(t X) ∈ S` for every real `t` (`lieSet S`). A function `φ` on
matrices has the right derivative `d` on `S` in the direction `X` (`HasRDeriv S φ X d`) if for every `M` in `S` the
curve `t ↦ φ(M exp(t X))` has derivative `d(M)` at `0`. Only the values of `φ` and `d` on `S` matter.

* **The Lie algebra.** `L` is a real vector space (the sum by the Lie product formula), it is closed, it is stable
  under `X ↦ exp(−t Y) X exp(t Y)` for `Y` in `L`, and so under commutators `X Y − Y X`
  (`sub_mem_lieSet_bracket`: the derivative at `t = 0`). It is spanned by finitely many of its elements, with
  coordinates which are continuous linear forms (`exists_coords`).
* **Additivity in the direction** (`HasRDeriv.add_dir`). If `φ` is continuous on `S` and its right derivatives
  `d_X`, `d_Y` in the directions `X`, `Y` are continuous on `S`, then `d_X + d_Y` is its right derivative in the
  direction `X + Y`. Proof: by the mean value inequality along `exp(s X)` and `exp(s Y)`,
  `φ(M (exp(t X / n) exp(t Y / n))ⁿ) − φ(M) = t (d_X(M) + d_Y(M)) + o(t)` uniformly in `n`, because all the points
  on the way stay close to `M`; and `(exp(t X / n) exp(t Y / n))ⁿ → exp(t (X + Y))` as `n → ∞`.
* **Mixed derivatives** (`hasDerivAt_of_mixed`, a form of Schwarz's theorem): if `∂_t u = p` and `∂_s p = r`
  everywhere, `r` is continuous at `(0, 0)` and `∂_s u (0, t) = q(t)`, then `q'(0) = r(0, 0)`.
* **The commutator** (`rderiv_bracket`). If `φ` is of class `C²` on `S` (`IsC2`: `φ`, its right derivatives and
  their right derivatives exist and are continuous on `S`), then `R_X R_Y φ − R_Y R_X φ = R_{XY − YX} φ` on `S`.
  Proof: for `u(s, t) = φ(M exp(s X) exp(t Y))`, `∂_t u = (R_Y φ)(M exp(s X) exp(t Y))` and
  `∂_s u = (R_{W(t)} φ)(M exp(s X) exp(t Y))` with `W(t) = exp(−t Y) X exp(t Y)`, because
  `exp(s X) exp(t Y) = exp(t Y) exp(s W(t))`. So `∂_s ∂_t u (0, 0) = R_X R_Y φ(M)`, while
  `∂_t ∂_s u (0, 0) = R_Y R_X φ(M) + R_{W'(0)} φ(M)` with `W'(0) = X Y − Y X`, by linearity in the direction; the two
  mixed derivatives are equal.
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnGroups.RightCalculus

open scoped _root_.Topology Matrix.Norms.Operator
open Filter
open TheoryLayer.Proofs.LieAlgebra (expCurve expCurve_zero expCurve_add hasDerivAt_expCurve_zero
  continuous_expCurve expCurve_mul_neg expCurve_smul expCurve_conj tendsto_trotter norm_one_le eventually_norm_le)

set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Closed monoids of matrices and their Lie algebra -/

/-- **A closed set of matrices which contains `1` and is closed under products.** -/
structure IsClosedMonoid (S : Set (Matrix I I ℂ)) : Prop where
  isClosed : IsClosed S
  one_mem : (1 : Matrix I I ℂ) ∈ S
  mul_mem : ∀ {a b : Matrix I I ℂ}, a ∈ S → b ∈ S → a * b ∈ S

/-- **The Lie algebra of `S`**: the matrices `X` with `exp(t X)` in `S` for every real `t`. -/
def lieSet (S : Set (Matrix I I ℂ)) : Set (Matrix I I ℂ) := {X | ∀ t : ℝ, expCurve X t ∈ S}

variable {S : Set (Matrix I I ℂ)}

theorem IsClosedMonoid.pow_mem (hS : IsClosedMonoid S) {a : Matrix I I ℂ} (ha : a ∈ S) : ∀ n : ℕ, a ^ n ∈ S
  | 0 => by rw [pow_zero]; exact hS.one_mem
  | n + 1 => by rw [pow_succ]; exact hS.mul_mem (hS.pow_mem ha n) ha

theorem zero_mem_lieSet (hS : IsClosedMonoid S) : (0 : Matrix I I ℂ) ∈ lieSet S := fun t => by
  have : expCurve (0 : Matrix I I ℂ) t = 1 := by simp [expCurve]
  rw [this]
  exact hS.one_mem

theorem smul_mem_lieSet (r : ℝ) {X : Matrix I I ℂ} (hX : X ∈ lieSet S) : r • X ∈ lieSet S := fun t => by
  rw [expCurve_smul]
  exact hX _

theorem neg_mem_lieSet {X : Matrix I I ℂ} (hX : X ∈ lieSet S) : -X ∈ lieSet S := by
  have := smul_mem_lieSet (-1) hX
  rwa [neg_one_smul] at this

/-- **The Lie algebra is closed under addition**, by the Lie product formula. -/
theorem add_mem_lieSet (hS : IsClosedMonoid S) {X Y : Matrix I I ℂ} (hX : X ∈ lieSet S) (hY : Y ∈ lieSet S) :
    X + Y ∈ lieSet S := fun t =>
  hS.isClosed.mem_of_tendsto (tendsto_trotter X Y t)
    (Eventually.of_forall fun n => hS.pow_mem (hS.mul_mem (hX _) (hY _)) n)

theorem sub_mem_lieSet (hS : IsClosedMonoid S) {X Y : Matrix I I ℂ} (hX : X ∈ lieSet S) (hY : Y ∈ lieSet S) :
    X - Y ∈ lieSet S := by
  rw [sub_eq_add_neg]
  exact add_mem_lieSet hS hX (neg_mem_lieSet hY)

theorem expCurve_neg_mul (X : Matrix I I ℂ) (t : ℝ) : expCurve (-X) t * expCurve X t = 1 := by
  have := expCurve_mul_neg (-X) t
  rwa [neg_neg] at this

/-- `W(t) = exp(−t Y) X exp(t Y)`. -/
noncomputable def conjCurve (X Y : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ := expCurve (-Y) t * X * expCurve Y t

theorem conjCurve_zero (X Y : Matrix I I ℂ) : conjCurve X Y 0 = X := by
  simp [conjCurve, expCurve_zero]

/-- `exp(−t Y) exp(s X) exp(t Y) = exp(s W(t))`. -/
theorem expCurve_conjCurve (X Y : Matrix I I ℂ) (t s : ℝ) :
    expCurve (conjCurve X Y t) s = expCurve (-Y) t * expCurve X s * expCurve Y t :=
  (expCurve_conj (expCurve_mul_neg Y t) X s).symm

/-- **The Lie algebra is stable under conjugation** by `exp(t Y)`, `Y` in the Lie algebra. -/
theorem conjCurve_mem_lieSet (hS : IsClosedMonoid S) {X Y : Matrix I I ℂ} (hX : X ∈ lieSet S)
    (hY : Y ∈ lieSet S) (t : ℝ) : conjCurve X Y t ∈ lieSet S := fun s => by
  rw [expCurve_conjCurve]
  exact hS.mul_mem (hS.mul_mem (neg_mem_lieSet hY t) (hX s)) (hY t)

theorem hasDerivAt_conjCurve (X Y : Matrix I I ℂ) : HasDerivAt (conjCurve X Y) (X * Y - Y * X) 0 := by
  have h := ((hasDerivAt_expCurve_zero (-Y)).mul_const X).mul (hasDerivAt_expCurve_zero Y)
  simp only [expCurve_zero, mul_one, one_mul] at h
  have e : -Y * X + X * Y = X * Y - Y * X := by rw [neg_mul]; abel
  rw [e] at h
  exact h

theorem continuous_conjCurve (X Y : Matrix I I ℂ) : Continuous (conjCurve X Y) :=
  ((continuous_expCurve (-Y)).mul continuous_const).mul (continuous_expCurve Y)

theorem isClosed_lieSet (hS : IsClosedMonoid S) : IsClosed (lieSet S) := by
  have : lieSet S = ⋂ t : ℝ, (fun X : Matrix I I ℂ => expCurve X t) ⁻¹' S := by
    ext X
    simp [lieSet]
  rw [this]
  refine isClosed_iInter fun t => hS.isClosed.preimage ?_
  unfold expCurve
  exact NormedSpace.exp_continuous.comp (continuous_const_smul t)

/-- **The Lie algebra is closed under commutators.** -/
theorem bracket_mem_lieSet (hS : IsClosedMonoid S) {X Y : Matrix I I ℂ} (hX : X ∈ lieSet S)
    (hY : Y ∈ lieSet S) : X * Y - Y * X ∈ lieSet S := by
  have h := (hasDerivAt_conjCurve X Y).tendsto_slope_zero
  refine (isClosed_lieSet hS).mem_of_tendsto h (Eventually.of_forall fun t => ?_)
  rw [zero_add, conjCurve_zero]
  exact smul_mem_lieSet _ (sub_mem_lieSet hS (conjCurve_mem_lieSet hS hX hY t) hX)

/-- The Lie algebra of `S`, as a real subspace of the space of matrices. -/
def lieSub (hS : IsClosedMonoid S) : Submodule ℝ (Matrix I I ℂ) where
  carrier := lieSet S
  add_mem' := add_mem_lieSet hS
  zero_mem' := zero_mem_lieSet hS
  smul_mem' r _ hX := smul_mem_lieSet r hX

/-- **Coordinates on the Lie algebra**: finitely many elements `b j` of the Lie algebra and continuous real linear
forms `ℓ j` on the space of matrices such that `W = Σ_j ℓ_j(W) b_j` for every `W` in the Lie algebra. -/
theorem exists_coords (hS : IsClosedMonoid S) : ∃ (n : ℕ) (b : Fin n → Matrix I I ℂ)
    (ℓ : Fin n → Matrix I I ℂ →L[ℝ] ℝ), (∀ j, b j ∈ lieSet S) ∧
      ∀ W ∈ lieSet S, W = ∑ j, ℓ j W • b j := by
  let B := Module.finBasis ℝ (lieSub hS)
  have hext : ∀ j, ∃ g : Matrix I I ℂ →ₗ[ℝ] ℝ, g.comp (lieSub hS).subtype = B.coord j :=
    fun j => LinearMap.exists_extend (B.coord j)
  choose g hg using hext
  refine ⟨_, fun j => (B j : Matrix I I ℂ), fun j => LinearMap.toContinuousLinearMap (g j), fun j => (B j).2,
    fun W hW => ?_⟩
  have hW' : W ∈ lieSub hS := hW
  have h2 := congrArg (Subtype.val) (B.sum_repr ⟨W, hW'⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  refine h2.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have h3 : g j W = B.coord j ⟨W, hW'⟩ := by
    rw [← hg j]
    rfl
  rw [LinearMap.coe_toContinuousLinearMap', h3]
  rfl

/-! ## Products of exponentials stay close to `1` -/

/-- `exp(s X) − 1` is of size `O(s)` near `s = 0`. -/
theorem exists_norm_expCurve_sub_one_le (X : Matrix I I ℂ) :
    ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧ ∀ s : ℝ, |s| < s₀ → ‖expCurve X s - 1‖ ≤ K * |s| := by
  have h : HasDerivAt (fun s => expCurve X s - 1) X 0 := (hasDerivAt_expCurve_zero X).sub_const 1
  obtain ⟨s₀, hs₀, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_norm_le h)
  refine ⟨‖X‖ + 1, s₀, by positivity, hs₀, fun s hs => ?_⟩
  have := hb (by rwa [Real.dist_0_eq_abs] : dist s 0 < s₀)
  simpa [expCurve_zero] using this

/-- **`u` is close to `1`, of size `α`**: `‖u‖ ≤ e^α` and `‖u − 1‖ ≤ e^α − 1`. -/
def Near (α : ℝ) (u : Matrix I I ℂ) : Prop := ‖u‖ ≤ Real.exp α ∧ ‖u - 1‖ ≤ Real.exp α - 1

theorem near_one : Near 0 (1 : Matrix I I ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [Real.exp_zero]
    exact norm_one_le
  · simp

theorem Near.mul {α β : ℝ} {u v : Matrix I I ℂ} (hu : Near α u) (hv : ‖v - 1‖ ≤ β) : Near (α + β) (u * v) := by
  have h1 : β + 1 ≤ Real.exp β := Real.add_one_le_exp β
  have hvn : ‖v‖ ≤ Real.exp β := by
    calc ‖v‖ = ‖(v - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - 1‖ + ‖(1 : Matrix I I ℂ)‖ := norm_add_le _ _
      _ ≤ β + 1 := add_le_add hv norm_one_le
      _ ≤ Real.exp β := h1
  have hα : 0 < Real.exp α := Real.exp_pos α
  refine ⟨?_, ?_⟩
  · rw [Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul hu.1 hvn (norm_nonneg _) hα.le)
  · have e : u * v - 1 = u * (v - 1) + (u - 1) := by noncomm_ring
    rw [e, Real.exp_add]
    calc ‖u * (v - 1) + (u - 1)‖ ≤ ‖u‖ * ‖v - 1‖ + ‖u - 1‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
      _ ≤ Real.exp α * β + (Real.exp α - 1) :=
          add_le_add (mul_le_mul hu.1 hv (norm_nonneg _) hα.le) hu.2
      _ ≤ Real.exp α * Real.exp β - 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]

theorem Near.mono {α β : ℝ} {u : Matrix I I ℂ} (hu : Near α u) (h : α ≤ β) : Near β u :=
  ⟨hu.1.trans (Real.exp_le_exp.2 h), hu.2.trans (sub_le_sub_right (Real.exp_le_exp.2 h) 1)⟩

theorem Near.norm_mul_sub_le {α : ℝ} {u : Matrix I I ℂ} (hu : Near α u) (M : Matrix I I ℂ) :
    ‖M * u - M‖ ≤ ‖M‖ * (Real.exp α - 1) := by
  have e : M * u - M = M * (u - 1) := by rw [mul_sub, mul_one]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _))

theorem Near.pow {β : ℝ} {x y : Matrix I I ℂ} (hx : ‖x - 1‖ ≤ β) (hy : ‖y - 1‖ ≤ β) :
    ∀ k : ℕ, Near (k * (2 * β)) ((x * y) ^ k)
  | 0 => by simpa using (near_one (I := I))
  | k + 1 => by
    have h := ((Near.pow hx hy k).mul hx).mul hy
    have e : (x * y) ^ (k + 1) = (x * y) ^ k * x * y := by rw [pow_succ, mul_assoc]
    rw [e]
    refine h.mono (le_of_eq ?_)
    push_cast
    ring

theorem abs_le_abs_of_mem_uIcc {σ a : ℝ} (h : σ ∈ Set.uIcc 0 a) : |σ| ≤ |a| := by
  rcases Set.mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    exact neg_le_neg h1

/-! ## Right derivatives -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`d` is the right derivative of `φ` on `S` in the direction `X`**: for every `M` in `S`, the curve
`t ↦ φ(M exp(t X))` has derivative `d(M)` at `0`. -/
def HasRDeriv (S : Set (Matrix I I ℂ)) (φ : Matrix I I ℂ → E) (X : Matrix I I ℂ) (d : Matrix I I ℂ → E) : Prop :=
  ∀ M ∈ S, HasDerivAt (fun t : ℝ => φ (M * expCurve X t)) (d M) 0

/-- The derivative of `t ↦ φ(M exp(t X))` at any time `s` is `d(M exp(s X))`. -/
theorem HasRDeriv.hasDerivAt {φ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (hS : IsClosedMonoid S) (hX : X ∈ lieSet S) {M : Matrix I I ℂ} (hM : M ∈ S) (s : ℝ) :
    HasDerivAt (fun t : ℝ => φ (M * expCurve X t)) (d (M * expCurve X s)) s := by
  have h1 : HasDerivAt (fun t : ℝ => φ (M * expCurve X s * expCurve X t)) (d (M * expCurve X s)) (s - s) := by
    rw [sub_self]
    exact h _ (hS.mul_mem hM (hX s))
  have h2 := h1.comp_sub_const s s
  have e : (fun t : ℝ => φ (M * expCurve X s * expCurve X (t - s))) = fun t => φ (M * expCurve X t) := by
    funext t
    rw [mul_assoc, ← expCurve_add, add_sub_cancel]
  rw [e] at h2
  exact h2

/-- The derivative of `s ↦ φ(M exp(s X) exp(t Y))` is the right derivative of `φ` in the direction
`W(t) = exp(−t Y) X exp(t Y)`, at `M exp(s X) exp(t Y)`. -/
theorem HasRDeriv.hasDerivAt_conj {φ : Matrix I I ℂ → E} {X Y : Matrix I I ℂ} {t : ℝ} {d : Matrix I I ℂ → E}
    (h : HasRDeriv S φ (conjCurve X Y t) d) (hS : IsClosedMonoid S) (hX : X ∈ lieSet S) (hY : Y ∈ lieSet S)
    {M : Matrix I I ℂ} (hM : M ∈ S) (s : ℝ) :
    HasDerivAt (fun s' : ℝ => φ (M * expCurve X s' * expCurve Y t)) (d (M * expCurve X s * expCurve Y t)) s := by
  have h1 : HasDerivAt (fun r : ℝ => φ (M * expCurve X s * expCurve Y t * expCurve (conjCurve X Y t) r))
      (d (M * expCurve X s * expCurve Y t)) (s - s) := by
    rw [sub_self]
    exact h _ (hS.mul_mem (hS.mul_mem hM (hX s)) (hY t))
  have h2 := h1.comp_sub_const s s
  have e : (fun s' : ℝ => φ (M * expCurve X s * expCurve Y t * expCurve (conjCurve X Y t) (s' - s))) =
      fun s' => φ (M * expCurve X s' * expCurve Y t) := by
    funext s'
    congr 1
    rw [expCurve_conjCurve]
    have e1 : expCurve Y t * expCurve (-Y) t = 1 := expCurve_mul_neg Y t
    have e2 : expCurve X s * expCurve X (s' - s) = expCurve X s' := by rw [← expCurve_add, add_sub_cancel]
    calc M * expCurve X s * expCurve Y t * (expCurve (-Y) t * expCurve X (s' - s) * expCurve Y t)
        = M * expCurve X s * (expCurve Y t * expCurve (-Y) t) * expCurve X (s' - s) * expCurve Y t := by
          simp only [mul_assoc]
      _ = M * (expCurve X s * expCurve X (s' - s)) * expCurve Y t := by
          rw [e1, mul_one]
          simp only [mul_assoc]
      _ = M * expCurve X s' * expCurve Y t := by rw [e2]
  rw [e] at h2
  exact h2

theorem HasRDeriv.eq_on {φ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d d' : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (h' : HasRDeriv S φ X d') {M : Matrix I I ℂ} (hM : M ∈ S) : d M = d' M :=
  (h M hM).unique (h' M hM)

/-- A right derivative depends only on the values on `S`. -/
theorem HasRDeriv.congr {φ ψ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d d' : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (hS : IsClosedMonoid S) (hX : X ∈ lieSet S) (hφ : ∀ M ∈ S, φ M = ψ M)
    (hd : ∀ M ∈ S, d M = d' M) : HasRDeriv S ψ X d' := by
  intro M hM
  rw [← hd M hM]
  refine (h M hM).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact (hφ _ (hS.mul_mem hM (hX t))).symm

theorem HasRDeriv.zero_dir (φ : Matrix I I ℂ → E) : HasRDeriv S φ 0 (fun _ => 0) := by
  intro M _
  have : (fun t : ℝ => φ (M * expCurve 0 t)) = fun _ => φ M := by
    funext t
    simp [expCurve]
  rw [this]
  exact hasDerivAt_const 0 _

/-- **The right derivative is homogeneous in the direction.** -/
theorem HasRDeriv.smul_dir {φ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (r : ℝ) : HasRDeriv S φ (r • X) (fun M => r • d M) := by
  intro M hM
  have h1 : HasDerivAt (fun t : ℝ => t * r) r 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
  have h2 : HasDerivAt (fun t : ℝ => φ (M * expCurve X t)) (d M) ((fun t : ℝ => t * r) 0) := by
    simpa using h M hM
  have h3 := h2.scomp 0 h1
  simpa [expCurve_smul, Function.comp_def] using h3

theorem HasRDeriv.add {φ ψ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d e : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (h' : HasRDeriv S ψ X e) :
    HasRDeriv S (fun M => φ M + ψ M) X (fun M => d M + e M) := fun M hM => (h M hM).add (h' M hM)

theorem HasRDeriv.const_smul {φ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (c : ℝ) : HasRDeriv S (fun M => c • φ M) X (fun M => c • d M) :=
  fun M hM => (h M hM).const_smul c

theorem HasRDeriv.sum {ι : Type*} (s : Finset ι) {φ : ι → Matrix I I ℂ → E} {X : Matrix I I ℂ}
    {d : ι → Matrix I I ℂ → E} (h : ∀ i ∈ s, HasRDeriv S (φ i) X (d i)) :
    HasRDeriv S (fun M => ∑ i ∈ s, φ i M) X (fun M => ∑ i ∈ s, d i M) :=
  fun M hM => HasDerivAt.fun_sum fun i hi => h i hi M hM

/-- **The mean value inequality along `exp(s X)`.** -/
theorem HasRDeriv.norm_sub_le {φ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (hS : IsClosedMonoid S) (hX : X ∈ lieSet S) {M : Matrix I I ℂ} (hM : M ∈ S) (c : E)
    {ε : ℝ} (a : ℝ) (hb : ∀ σ ∈ Set.uIcc 0 a, ‖d (M * expCurve X σ) - c‖ ≤ ε) :
    ‖φ (M * expCurve X a) - φ M - a • c‖ ≤ ε * |a| := by
  have hder : ∀ σ ∈ Set.uIcc (0 : ℝ) a, HasDerivWithinAt (fun σ : ℝ => φ (M * expCurve X σ) - σ • c)
      (d (M * expCurve X σ) - c) (Set.uIcc 0 a) σ := fun σ _ => by
    have h0 : HasDerivAt (fun σ : ℝ => σ • c) c σ := by simpa using (hasDerivAt_id σ).smul_const c
    exact ((h.hasDerivAt hS hX hM σ).sub h0).hasDerivWithinAt
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb (convex_uIcc 0 a) Set.left_mem_uIcc
    Set.right_mem_uIcc
  have e : φ (M * expCurve X a) - φ M - a • c =
      (φ (M * expCurve X a) - a • c) - (φ (M * expCurve X 0) - (0 : ℝ) • c) := by
    rw [expCurve_zero, mul_one, zero_smul, sub_zero]
    abel
  rw [e]
  exact h1.trans_eq (by rw [sub_zero, Real.norm_eq_abs])

/-- **The right derivative is additive in the direction**, for a continuous function with continuous right
derivatives: the Lie product formula and the mean value inequality. -/
theorem HasRDeriv.add_dir (hS : IsClosedMonoid S) {φ : Matrix I I ℂ → E} (hφ : ContinuousOn φ S)
    {X Y : Matrix I I ℂ} (hX : X ∈ lieSet S) (hY : Y ∈ lieSet S) {dX dY : Matrix I I ℂ → E}
    (hdX : HasRDeriv S φ X dX) (hdY : HasRDeriv S φ Y dY) (hcX : ContinuousOn dX S) (hcY : ContinuousOn dY S) :
    HasRDeriv S φ (X + Y) (fun M => dX M + dY M) := by
  intro M hM
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c / 2 := half_pos hc
  obtain ⟨δ₁, hδ₁, hX'⟩ := Metric.continuousWithinAt_iff.1 (hcX M hM) (c / 2) hε
  obtain ⟨δ₂, hδ₂, hY'⟩ := Metric.continuousWithinAt_iff.1 (hcY M hM) (c / 2) hε
  obtain ⟨K₁, s₁, hK₁, hs₁, hb₁⟩ := exists_norm_expCurve_sub_one_le X
  obtain ⟨K₂, s₂, hK₂, hs₂, hb₂⟩ := exists_norm_expCurve_sub_one_le Y
  have hsmall : ∀ᶠ τ : ℝ in 𝓝 0, ‖M‖ * (Real.exp (2 * max K₁ K₂ * |τ|) - 1) < min δ₁ δ₂ := by
    have hcont : Continuous fun τ : ℝ => ‖M‖ * (Real.exp (2 * max K₁ K₂ * |τ|) - 1) := by fun_prop
    have h0 : ‖M‖ * (Real.exp (2 * max K₁ K₂ * |(0 : ℝ)|) - 1) < min δ₁ δ₂ := by
      simpa using lt_min hδ₁ hδ₂
    exact (hcont.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [hsmall, Metric.ball_mem_nhds (0 : ℝ) hs₁, Metric.ball_mem_nhds (0 : ℝ) hs₂] with τ hτ hτ₁ hτ₂
  rw [Metric.mem_ball, Real.dist_0_eq_abs] at hτ₁ hτ₂
  simp only [zero_add, expCurve_zero, mul_one]
  set K := max K₁ K₂ with hKdef
  have hK : 0 ≤ K := hK₁.trans (le_max_left _ _)
  set v := dX M + dY M with hv
  -- the estimate along the polygons `(exp(τ X / n) exp(τ Y / n))ᵏ`
  have hpoly : ∀ n : ℕ, 0 < n →
      ‖φ (M * (expCurve X (τ / n) * expCurve Y (τ / n)) ^ n) - φ M - τ • v‖ ≤ c * |τ| := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set a : ℝ := τ / n with ha
    have han : (n : ℝ) * |a| = |τ| := by
      rw [ha, abs_div, Nat.abs_cast]
      field_simp
    have hale : |a| ≤ |τ| := by
      rw [← han]
      nlinarith [abs_nonneg a]
    have hxa : ‖expCurve X a - 1‖ ≤ K * |a| :=
      (hb₁ a (hale.trans_lt hτ₁)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hya : ‖expCurve Y a - 1‖ ≤ K * |a| :=
      (hb₂ a (hale.trans_lt hτ₂)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    have hKa : 0 ≤ K * |a| := mul_nonneg hK (abs_nonneg _)
    have hnear := Near.pow hxa hya
    have hclose : ∀ k : ℕ, k < n → ∀ u : Matrix I I ℂ, Near (k * (2 * (K * |a|)) + K * |a| + K * |a|) u →
        dist (M * u) M < min δ₁ δ₂ := by
      intro k hk u hu
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have hle : k * (2 * (K * |a|)) + K * |a| + K * |a| ≤ 2 * K * |τ| := by
        calc (k : ℝ) * (2 * (K * |a|)) + K * |a| + K * |a| = (k + 1 : ℝ) * (2 * (K * |a|)) := by ring
          _ ≤ n * (2 * (K * |a|)) := mul_le_mul_of_nonneg_right hk' (by positivity)
          _ = 2 * K * (n * |a|) := by ring
          _ = 2 * K * |τ| := by rw [han]
      rw [dist_eq_norm]
      exact ((hu.mono hle).norm_mul_sub_le M).trans_lt hτ
    have hind : ∀ k : ℕ, k ≤ n →
        ‖φ (M * (expCurve X a * expCurve Y a) ^ k) - φ M - ((k : ℝ) * a) • v‖ ≤ c * (k * |a|) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hk' : k < n := hk
        have ih' := ih hk'.le
        set Q := expCurve X a * expCurve Y a with hQ
        have hN : M * Q ^ k ∈ S := hS.mul_mem hM (hS.pow_mem (hS.mul_mem (hX a) (hY a)) k)
        have hN' : M * Q ^ k * expCurve X a ∈ S := hS.mul_mem hN (hX a)
        have hstepX : ‖φ (M * Q ^ k * expCurve X a) - φ (M * Q ^ k) - a • dX M‖ ≤ c / 2 * |a| := by
          refine hdX.norm_sub_le hS hX hN (dX M) a fun σ hσ => ?_
          have hσ' : |σ| ≤ |a| := abs_le_abs_of_mem_uIcc hσ
          have hmem : M * Q ^ k * expCurve X σ ∈ S := hS.mul_mem hN (hX σ)
          have hσK : ‖expCurve X σ - 1‖ ≤ K * |a| + K * |a| :=
            ((hb₁ σ ((hσ'.trans hale).trans_lt hτ₁)).trans
              (mul_le_mul (le_max_left _ _) hσ' (abs_nonneg _) hK)).trans (le_add_of_nonneg_right hKa)
          have hnr : Near (k * (2 * (K * |a|)) + K * |a| + K * |a|) (Q ^ k * expCurve X σ) := by
            have := (hnear k).mul hσK
            rwa [← add_assoc] at this
          have hd := hclose k hk' _ hnr
          rw [← mul_assoc] at hd
          have := hX' hmem (hd.trans_le (min_le_left _ _))
          rw [dist_eq_norm] at this
          exact this.le
        have hstepY : ‖φ (M * Q ^ k * expCurve X a * expCurve Y a) - φ (M * Q ^ k * expCurve X a) - a • dY M‖ ≤
            c / 2 * |a| := by
          refine hdY.norm_sub_le hS hY hN' (dY M) a fun σ hσ => ?_
          have hσ' : |σ| ≤ |a| := abs_le_abs_of_mem_uIcc hσ
          have hmem : M * Q ^ k * expCurve X a * expCurve Y σ ∈ S := hS.mul_mem hN' (hY σ)
          have hσK : ‖expCurve Y σ - 1‖ ≤ K * |a| :=
            (hb₂ σ ((hσ'.trans hale).trans_lt hτ₂)).trans (mul_le_mul (le_max_right _ _) hσ' (abs_nonneg _) hK)
          have hnr : Near (k * (2 * (K * |a|)) + K * |a| + K * |a|) (Q ^ k * expCurve X a * expCurve Y σ) :=
            ((hnear k).mul hxa).mul hσK
          have hd := hclose k hk' _ hnr
          rw [← mul_assoc, ← mul_assoc] at hd
          have := hY' hmem (hd.trans_le (min_le_right _ _))
          rw [dist_eq_norm] at this
          exact this.le
        have e1 : M * Q ^ (k + 1) = M * Q ^ k * expCurve X a * expCurve Y a := by
          rw [pow_succ, hQ]
          simp only [mul_assoc]
        have e2 : φ (M * Q ^ (k + 1)) - φ M - (((k + 1 : ℕ) : ℝ) * a) • v =
            (φ (M * Q ^ k) - φ M - ((k : ℝ) * a) • v) +
              (φ (M * Q ^ k * expCurve X a) - φ (M * Q ^ k) - a • dX M) +
              (φ (M * Q ^ k * expCurve X a * expCurve Y a) - φ (M * Q ^ k * expCurve X a) - a • dY M) := by
          rw [e1, hv]
          push_cast
          simp only [add_mul, one_mul, add_smul, smul_add]
          abel
        rw [e2]
        calc _ ≤ ‖φ (M * Q ^ k) - φ M - ((k : ℝ) * a) • v‖ +
              ‖φ (M * Q ^ k * expCurve X a) - φ (M * Q ^ k) - a • dX M‖ +
              ‖φ (M * Q ^ k * expCurve X a * expCurve Y a) - φ (M * Q ^ k * expCurve X a) - a • dY M‖ :=
              norm_add₃_le
          _ ≤ c * (k * |a|) + c / 2 * |a| + c / 2 * |a| := add_le_add (add_le_add ih' hstepX) hstepY
          _ = c * (((k + 1 : ℕ) : ℝ) * |a|) := by
              push_cast
              ring
    have h := hind n le_rfl
    have e3 : (n : ℝ) * a = τ := by
      rw [ha]
      field_simp
    rw [e3, han] at h
    exact h
  -- the limit `n → ∞`
  have hmemlim : M * expCurve (X + Y) τ ∈ S := hS.mul_mem hM (add_mem_lieSet hS hX hY τ)
  have hlim1 : Tendsto (fun n : ℕ => M * (expCurve X (τ / n) * expCurve Y (τ / n)) ^ n) atTop
      (𝓝[S] (M * expCurve (X + Y) τ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_trotter X Y τ).const_mul M,
      Eventually.of_forall fun n => hS.mul_mem hM (hS.pow_mem (hS.mul_mem (hX _) (hY _)) n)⟩
  have hlim2 : Tendsto (fun n : ℕ => φ (M * (expCurve X (τ / n) * expCurve Y (τ / n)) ^ n)) atTop
      (𝓝 (φ (M * expCurve (X + Y) τ))) := (hφ _ hmemlim).tendsto.comp hlim1
  have hlim3 := ((hlim2.sub_const (φ M)).sub_const (τ • v)).norm
  refine le_of_tendsto hlim3 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  exact hpoly n hn

/-! ## Functions of class `C¹` and `C²`: linearity in the direction -/

/-- **`φ` is of class `C¹` on `S`**: it is continuous on `S`, and in every direction of the Lie algebra it has a
right derivative which is continuous on `S`. -/
def IsC1 (S : Set (Matrix I I ℂ)) (φ : Matrix I I ℂ → E) : Prop :=
  ContinuousOn φ S ∧ ∀ W ∈ lieSet S, ∃ d, HasRDeriv S φ W d ∧ ContinuousOn d S

/-- **`φ` is of class `C²` on `S`**: it is continuous on `S`, and in every direction of the Lie algebra it has a
right derivative which is of class `C¹` on `S`. -/
def IsC2 (S : Set (Matrix I I ℂ)) (φ : Matrix I I ℂ → E) : Prop :=
  ContinuousOn φ S ∧ ∀ W ∈ lieSet S, ∃ d, HasRDeriv S φ W d ∧ IsC1 S d

theorem IsC2.isC1 {φ : Matrix I I ℂ → E} (h : IsC2 S φ) : IsC1 S φ :=
  ⟨h.1, fun W hW => let ⟨d, hd, hd1⟩ := h.2 W hW; ⟨d, hd, hd1.1⟩⟩

theorem HasRDeriv.continuousOn {φ : Matrix I I ℂ → E} {X : Matrix I I ℂ} {d : Matrix I I ℂ → E}
    (h : HasRDeriv S φ X d) (hφ : IsC1 S φ) (hX : X ∈ lieSet S) : ContinuousOn d S := by
  obtain ⟨d', hd', hc⟩ := hφ.2 X hX
  exact hc.congr fun M hM => h.eq_on hd' hM

/-- **The right derivative of a function of class `C¹` is additive in the direction.** -/
theorem IsC1.add_dir (hS : IsClosedMonoid S) {φ : Matrix I I ℂ → E} (hφ : IsC1 S φ) {X Y : Matrix I I ℂ}
    (hX : X ∈ lieSet S) (hY : Y ∈ lieSet S) {dX dY : Matrix I I ℂ → E} (hdX : HasRDeriv S φ X dX)
    (hdY : HasRDeriv S φ Y dY) : HasRDeriv S φ (X + Y) (fun M => dX M + dY M) :=
  HasRDeriv.add_dir hS hφ.1 hX hY hdX hdY (hdX.continuousOn hφ hX) (hdY.continuousOn hφ hY)

/-- **The right derivative of a function of class `C¹` in the direction of a linear combination.** -/
theorem IsC1.sum_dir (hS : IsClosedMonoid S) {φ : Matrix I I ℂ → E} (hφ : IsC1 S φ) {ι : Type*} (s : Finset ι)
    {b : ι → Matrix I I ℂ} (hb : ∀ j, b j ∈ lieSet S) {d : ι → Matrix I I ℂ → E}
    (hd : ∀ j, HasRDeriv S φ (b j) (d j)) (c : ι → ℝ) :
    (∑ j ∈ s, c j • b j) ∈ lieSet S ∧ HasRDeriv S φ (∑ j ∈ s, c j • b j) (fun M => ∑ j ∈ s, c j • d j M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero_mem_lieSet hS, HasRDeriv.zero_dir φ⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨add_mem_lieSet hS (smul_mem_lieSet _ (hb a)) ih.1,
      hφ.add_dir hS (smul_mem_lieSet _ (hb a)) ih.1 ((hd a).smul_dir (c a)) ih.2⟩

/-- **The right derivative of a function of class `C¹`, in coordinates of the Lie algebra.** -/
theorem IsC1.rderiv_eq_sum (hS : IsClosedMonoid S) {φ : Matrix I I ℂ → E} (hφ : IsC1 S φ) {n : ℕ}
    {b : Fin n → Matrix I I ℂ} (hb : ∀ j, b j ∈ lieSet S) {ℓ : Fin n → Matrix I I ℂ →L[ℝ] ℝ}
    (hrep : ∀ W ∈ lieSet S, W = ∑ j, ℓ j W • b j) {d : Fin n → Matrix I I ℂ → E}
    (hd : ∀ j, HasRDeriv S φ (b j) (d j)) {W : Matrix I I ℂ} (hW : W ∈ lieSet S) {dW : Matrix I I ℂ → E}
    (hdW : HasRDeriv S φ W dW) {N : Matrix I I ℂ} (hN : N ∈ S) : dW N = ∑ j, ℓ j W • d j N := by
  have h := (hφ.sum_dir hS Finset.univ hb hd (fun j => ℓ j W)).2
  rw [← hrep W hW] at h
  exact hdW.eq_on h hN

/-! ## Mixed derivatives -/

/-- **Mixed derivatives** (a form of Schwarz's theorem). Let `u(s, t)` have the partial derivative `∂_t u = p`
everywhere, let `p` have the partial derivative `∂_s p = r` everywhere, with `r` continuous at `(0, 0)`, and let
`q(t)` be the partial derivative `∂_s u (0, t)`. Then `q` has derivative `r(0, 0)` at `0`. -/
theorem hasDerivAt_of_mixed {u p r : ℝ → ℝ → E} {q : ℝ → E}
    (hp : ∀ s t, HasDerivAt (fun t' => u s t') (p s t) t)
    (hq : ∀ t, HasDerivAt (fun s' => u s' t) (q t) 0)
    (hr : ∀ s t, HasDerivAt (fun s' => p s' t) (r s t) s)
    (hrc : ContinuousAt (fun z : ℝ × ℝ => r z.1 z.2) (0, 0)) : HasDerivAt q (r 0 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hr'⟩ := Metric.continuousAt_iff.1 hrc c hc
  have hr'' : ∀ s t : ℝ, |s| < δ → |t| < δ → ‖r s t - r 0 0‖ ≤ c := by
    intro s t hs ht
    have h1 : dist (s, t) ((0 : ℝ), (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
      exact max_lt hs ht
    have h2 := hr' h1
    rw [dist_eq_norm] at h2
    exact h2.le
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with k hk
  rw [Metric.mem_ball, Real.dist_0_eq_abs] at hk
  simp only [zero_add]
  set α := r 0 0 with hα
  have key : ∀ h : ℝ, |h| < δ → ‖u h k - u 0 k - (u h 0 - u 0 0) - (h * k) • α‖ ≤ c * |h| * |k| := by
    intro h hh
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) k, HasDerivWithinAt (fun t => u h t - u 0 t - (h * t) • α)
        (p h t - p 0 t - h • α) (Set.uIcc 0 k) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => (h * t) • α) (h • α) t := by
        have := ((hasDerivAt_id t).const_mul h).smul_const α
        simpa using this
      exact (((hp h t).sub (hp 0 t)).sub h1).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) k, ‖p h t - p 0 t - h • α‖ ≤ c * |h| := by
      intro t ht
      have ht' : |t| < δ := (abs_le_abs_of_mem_uIcc ht).trans_lt hk
      have hP : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivWithinAt (fun s => p s t - s • α) (r s t - α)
          (Set.uIcc 0 h) s := by
        intro s _
        have h1 : HasDerivAt (fun s : ℝ => s • α) α s := by simpa using (hasDerivAt_id s).smul_const α
        exact ((hr s t).sub h1).hasDerivWithinAt
      have hPb : ∀ s ∈ Set.uIcc (0 : ℝ) h, ‖r s t - α‖ ≤ c := fun s hs =>
        hr'' s t ((abs_le_abs_of_mem_uIcc hs).trans_lt hh) ht'
      have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hP hPb (convex_uIcc 0 h) Set.left_mem_uIcc
        Set.right_mem_uIcc
      simp only [zero_smul, sub_zero, Real.norm_eq_abs] at h2
      rwa [sub_right_comm] at h2
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG hbound (convex_uIcc 0 k) Set.left_mem_uIcc
      Set.right_mem_uIcc
    simp only [mul_zero, zero_smul, sub_zero, Real.norm_eq_abs] at h3
    rwa [sub_right_comm] at h3
  have hlim : Tendsto (fun h : ℝ => h⁻¹ • (u h k - u 0 k - (u h 0 - u 0 0) - (h * k) • α)) (𝓝[≠] 0)
      (𝓝 (q k - q 0 - k • α)) := by
    have h1 := (hq k).tendsto_slope_zero
    have h2 := (hq 0).tendsto_slope_zero
    have h3 : Tendsto (fun h : ℝ => h⁻¹ • ((h * k) • α)) (𝓝[≠] 0) (𝓝 (k • α)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    refine ((h1.sub h2).sub h3).congr fun h => ?_
    simp only [zero_add, smul_sub]
  refine le_of_tendsto hlim.norm ?_
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < δ := by
    have : ∀ᶠ h : ℝ in 𝓝 0, |h| < δ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      rwa [Metric.mem_ball, Real.dist_0_eq_abs] at hh
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with h hh hne
  rw [norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpos : 0 < |h| := abs_pos.2 hne
  calc |h|⁻¹ * ‖u h k - u 0 k - (u h 0 - u 0 0) - (h * k) • α‖ ≤ |h|⁻¹ * (c * |h| * |k|) :=
        mul_le_mul_of_nonneg_left (key h hh) (inv_nonneg.2 hpos.le)
    _ = c * |k| := by field_simp

/-! ## The commutator of right derivatives -/

/-- **The commutator of right derivatives**: `R_X R_Y φ − R_Y R_X φ = R_{XY − YX} φ` on `S`, for a function `φ` of
class `C²` and `X`, `Y` in the Lie algebra. Here `dY = R_Y φ`, `dXY = R_X dY`, `dX = R_X φ`, `dYX = R_Y dX` and
`dB = R_{XY − YX} φ`. -/
theorem rderiv_bracket (hS : IsClosedMonoid S) {φ : Matrix I I ℂ → E} (hφ : IsC2 S φ) {X Y : Matrix I I ℂ}
    (hX : X ∈ lieSet S) (hY : Y ∈ lieSet S) {dX dY dXY dYX dB : Matrix I I ℂ → E}
    (hdX : HasRDeriv S φ X dX) (hdY : HasRDeriv S φ Y dY) (hdXY : HasRDeriv S dY X dXY)
    (hdYX : HasRDeriv S dX Y dYX) (hdB : HasRDeriv S φ (X * Y - Y * X) dB) {M : Matrix I I ℂ} (hM : M ∈ S) :
    dXY M - dYX M = dB M := by
  obtain ⟨n, b, ℓ, hb, hrep⟩ := exists_coords hS
  have hφ1 := hφ.isC1
  -- `D W = R_W φ` and `D2 W V = R_V R_W φ`
  choose! D hD hD1 using hφ.2
  have hex2 : ∀ W ∈ lieSet S, ∀ V ∈ lieSet S, ∃ d, HasRDeriv S (D W) V d ∧ ContinuousOn d S :=
    fun W hW => (hD1 W hW).2
  choose! D2 hD2 hD2c using hex2
  have hW : ∀ t, conjCurve X Y t ∈ lieSet S := conjCurve_mem_lieSet hS hX hY
  have hXY := bracket_mem_lieSet hS hX hY
  -- linearity in the direction
  have lin1 : ∀ V ∈ lieSet S, ∀ N ∈ S, D V N = ∑ j, ℓ j V • D (b j) N := fun V hV N hN =>
    hφ1.rderiv_eq_sum hS hb hrep (fun j => hD (b j) (hb j)) hV (hD V hV) hN
  have lin2 : ∀ V ∈ lieSet S, ∀ N ∈ S, D2 Y V N = ∑ j, ℓ j V • D2 Y (b j) N := fun V hV N hN =>
    (hD1 Y hY).rderiv_eq_sum hS hb hrep (fun j => hD2 Y hY (b j) (hb j)) hV (hD2 Y hY V hV) hN
  have lin3 : ∀ V ∈ lieSet S, ∀ N ∈ S, D2 V Y N = ∑ j, ℓ j V • D2 (b j) Y N := by
    intro V hV N hN
    have h1 : HasRDeriv S (fun N => ∑ j, ℓ j V • D (b j) N) Y (fun N => ∑ j, ℓ j V • D2 (b j) Y N) :=
      HasRDeriv.sum Finset.univ fun j _ => (hD2 (b j) (hb j) Y hY).const_smul (ℓ j V)
    have h2 : HasRDeriv S (D V) Y (fun N => ∑ j, ℓ j V • D2 (b j) Y N) :=
      h1.congr hS hY (fun N hN => (lin1 V hV N hN).symm) (fun _ _ => rfl)
    exact (hD2 V hV Y hY).eq_on h2 hN
  -- the function `u(s, t) = φ(M exp(s X) exp(t Y))` and its derivatives
  have hNmem : ∀ z : ℝ × ℝ, M * expCurve X z.1 * expCurve Y z.2 ∈ S := fun z =>
    hS.mul_mem (hS.mul_mem hM (hX z.1)) (hY z.2)
  have hNcont : Continuous fun z : ℝ × ℝ => M * expCurve X z.1 * expCurve Y z.2 :=
    (continuous_const.mul ((continuous_expCurve X).comp continuous_fst)).mul
      ((continuous_expCurve Y).comp continuous_snd)
  have hp : ∀ s t, HasDerivAt (fun t' : ℝ => φ (M * expCurve X s * expCurve Y t'))
      (D Y (M * expCurve X s * expCurve Y t)) t := fun s t =>
    (hD Y hY).hasDerivAt hS hY (hS.mul_mem hM (hX s)) t
  have hq : ∀ t, HasDerivAt (fun s' : ℝ => φ (M * expCurve X s' * expCurve Y t))
      (D (conjCurve X Y t) (M * expCurve X 0 * expCurve Y t)) 0 := fun t =>
    (hD _ (hW t)).hasDerivAt_conj hS hX hY hM 0
  have hr : ∀ s t, HasDerivAt (fun s' : ℝ => D Y (M * expCurve X s' * expCurve Y t))
      (D2 Y (conjCurve X Y t) (M * expCurve X s * expCurve Y t)) s := fun s t =>
    (hD2 Y hY _ (hW t)).hasDerivAt_conj hS hX hY hM s
  have hrc : ContinuousAt (fun z : ℝ × ℝ => D2 Y (conjCurve X Y z.2) (M * expCurve X z.1 * expCurve Y z.2))
      (0, 0) := by
    have e : (fun z : ℝ × ℝ => D2 Y (conjCurve X Y z.2) (M * expCurve X z.1 * expCurve Y z.2)) =
        fun z => ∑ j, ℓ j (conjCurve X Y z.2) • D2 Y (b j) (M * expCurve X z.1 * expCurve Y z.2) :=
      funext fun z => lin2 _ (hW z.2) _ (hNmem z)
    rw [e]
    refine Continuous.continuousAt (continuous_finsetSum _ fun j _ => ?_)
    exact ((ℓ j).continuous.comp ((continuous_conjCurve X Y).comp continuous_snd)).smul
      ((hD2c Y hY (b j) (hb j)).comp_continuous hNcont hNmem)
  -- the mixed derivative, in two ways
  have h1 := hasDerivAt_of_mixed (u := fun s t => φ (M * expCurve X s * expCurve Y t))
    (p := fun s t => D Y (M * expCurve X s * expCurve Y t))
    (r := fun s t => D2 Y (conjCurve X Y t) (M * expCurve X s * expCurve Y t))
    (q := fun t => D (conjCurve X Y t) (M * expCurve X 0 * expCurve Y t)) hp hq hr hrc
  have h2 : HasDerivAt (fun t => D (conjCurve X Y t) (M * expCurve X 0 * expCurve Y t))
      (∑ j, (ℓ j (conjCurve X Y 0) • D2 (b j) Y M + ℓ j (X * Y - Y * X) • D (b j) (M * expCurve Y 0))) 0 := by
    have e : (fun t => D (conjCurve X Y t) (M * expCurve X 0 * expCurve Y t)) =
        fun t => ∑ j, ℓ j (conjCurve X Y t) • D (b j) (M * expCurve Y t) := funext fun t => by
      rw [expCurve_zero, mul_one]
      exact lin1 _ (hW t) _ (hS.mul_mem hM (hY t))
    rw [e]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h3 : HasDerivAt (fun t => ℓ j (conjCurve X Y t)) (ℓ j (X * Y - Y * X)) 0 :=
      (ℓ j).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_conjCurve X Y)
    have h4 : HasDerivAt (fun t => D (b j) (M * expCurve Y t)) (D2 (b j) Y M) 0 := hD2 (b j) (hb j) Y hY M hM
    exact h3.smul h4
  have e := h1.unique h2
  simp only [conjCurve_zero, expCurve_zero, mul_one, Finset.sum_add_distrib] at e
  rw [← lin3 X hX M hM, ← lin1 _ hXY M hM] at e
  have e1 : dXY M = D2 Y X M :=
    (hdXY.congr hS hX (fun N hN => hdY.eq_on (hD Y hY) hN) (fun _ _ => rfl)).eq_on (hD2 Y hY X hX) hM
  have e2 : dYX M = D2 X Y M :=
    (hdYX.congr hS hY (fun N hN => hdX.eq_on (hD X hX) hN) (fun _ _ => rfl)).eq_on (hD2 X hX Y hY) hM
  have e3 : dB M = D (X * Y - Y * X) M := hdB.eq_on (hD _ hXY) hM
  rw [e1, e2, e3, e, add_sub_cancel_left]

end TheoryLayer.Proofs.FunctionsOnGroups.RightCalculus
