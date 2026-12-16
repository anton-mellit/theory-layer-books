import Mathlib
import TheoryLayer.Proofs.LieAlgebra.Analysis

/-!
# The derivative of a continuous representation of the unitary group (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.LieAlgebra`. It uses only Mathlib. Complex matrices carry the
operator norm (`Matrix.Norms.Operator`, scoped), as in `TheoryLayer.Proofs.LieAlgebra.Analysis`.

* `tendsto_trotter`: **the Lie product formula** `exp(t (X + Y)) = lim_n (exp(t X / n) exp(t Y / n))ⁿ`, from the
  telescoping bound `‖aⁿ − bⁿ‖ ≤ n Mⁿ⁻¹ ‖a − b‖` (`norm_pow_sub_pow_le`);
* `IsContRep`: a function `π` of complex matrices which is multiplicative and continuous on the unitary matrices;
* `dRep π X`: its derivative in the direction of a skew-Hermitian matrix `X`, with `π(exp(t X)) = exp(t dπ(X))`
  (`rep_expCurve`);
* `dRep_smul`, `dRep_add`: `dπ` is real linear on the skew-Hermitian matrices (the sum by the Lie product formula);
* `dRep_conj`: **equivariance** `dπ(g X g*) = π(g) dπ(X) π(g*)` for unitary `g`;
* `decompose`, `decompose_unique`: every complex matrix is `A + i B` with `A`, `B` skew-Hermitian, uniquely;
* `dC π`: the complexified derivative `dπ(A) + i dπ(B)`, which is complex linear (`dCLin`);
* `dRep_bracket`, `dC_bracket`: `dπ` respects commutators (differentiating the equivariance at `g = exp(s Y)`).
-/

noncomputable section

namespace TheoryLayer.Proofs.LieAlgebra

open scoped _root_.Topology Matrix.Norms.Operator
open Filter

set_option linter.unusedSectionVars false

/-! ## The Lie product formula -/

section Trotter

/-- **Telescoping**: `‖aⁿ − bⁿ‖ ≤ n Mⁿ⁻¹ ‖a − b‖` when `‖a‖, ‖b‖ ≤ M`. -/
theorem norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] (a b : 𝔸) {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ n * M ^ (n - 1) * ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have hM : 0 ≤ M := (norm_nonneg _).trans ha
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have ih := norm_pow_sub_pow_le a b ha hb n
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]; abel
    have hbn : ‖b ^ n‖ ≤ M ^ n := (norm_pow_le' b hn).trans (pow_le_pow_left₀ (norm_nonneg _) hb n)
    rw [e]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖ ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * (n * M ^ (n - 1) * ‖a - b‖) + ‖a - b‖ * M ^ n := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1 - 1) * ‖a - b‖ := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          push_cast
          ring

/-- A curve with a derivative at `0` grows at most linearly near `0`. -/
theorem eventually_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {v : E}
    (h : HasDerivAt g v 0) : ∀ᶠ s in 𝓝 (0 : ℝ), ‖g s‖ ≤ ‖g 0‖ + (‖v‖ + 1) * |s| := by
  have := (hasDerivAt_iff_isLittleO.1 h).def one_pos
  filter_upwards [this] with s hs
  simp only [sub_zero, one_mul, Real.norm_eq_abs] at hs
  have h1 : ‖g s‖ ≤ ‖g s - g 0 - s • v‖ + ‖g 0‖ + ‖s • v‖ := by
    calc ‖g s‖ = ‖(g s - g 0 - s • v) + g 0 + s • v‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  rw [norm_smul, Real.norm_eq_abs] at h1
  nlinarith [abs_nonneg s, norm_nonneg v]

/-- A curve vanishing to first order at `0`: `n ‖f(t / n)‖ → 0`. -/
theorem tendsto_nat_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (h : HasDerivAt f 0 0) (h0 : f 0 = 0) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖f (t / n)‖) atTop (𝓝 0) := by
  have hlo := hasDerivAt_iff_isLittleO.1 h
  simp only [h0, sub_zero, smul_zero] at hlo
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε / (|t| + 1) := div_pos hε (by positivity)
  have ht : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (hlo.def hc), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have e : (n : ℝ) * (ε / (|t| + 1) * ‖t / n‖) = ε / (|t| + 1) * |t| := by
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    field_simp
  calc (n : ℝ) * ‖f (t / n)‖ ≤ n * (ε / (|t| + 1) * ‖t / n‖) := by gcongr
    _ = ε / (|t| + 1) * |t| := e
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg t]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem norm_one_le : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · rw [Subsingleton.elim (1 : Matrix I I ℂ) 0, norm_zero]
    exact zero_le_one
  · rw [norm_one]

theorem expCurve_nat_mul (X : Matrix I I ℂ) (s : ℝ) (n : ℕ) : expCurve X (n * s) = expCurve X s ^ n := by
  induction n with
  | zero => simp [expCurve_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, expCurve_add, ih, pow_succ]

/-- **The Lie product formula**: `exp(t (X + Y)) = lim_n (exp(t X / n) exp(t Y / n))ⁿ`. -/
theorem tendsto_trotter (X Y : Matrix I I ℂ) (t : ℝ) :
    Tendsto (fun n : ℕ => (expCurve X (t / n) * expCurve Y (t / n)) ^ n) atTop (𝓝 (expCurve (X + Y) t)) := by
  set g : ℝ → Matrix I I ℂ := fun s => expCurve X s * expCurve Y s with hgdef
  set h : ℝ → Matrix I I ℂ := expCurve (X + Y) with hhdef
  have hg : HasDerivAt g (X + Y) 0 := by
    have := (hasDerivAt_expCurve_zero X).mul (hasDerivAt_expCurve_zero Y)
    simp only [expCurve_zero, mul_one, one_mul] at this
    exact this
  have hh : HasDerivAt h (X + Y) 0 := hasDerivAt_expCurve_zero _
  have hf : HasDerivAt (fun s => g s - h s) 0 0 := by
    have := hg.sub hh
    rwa [sub_self] at this
  have hf0 : g 0 - h 0 = 0 := by simp [hgdef, hhdef, expCurve_zero]
  have ht : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  set K : ℝ := ‖X + Y‖ + 1
  have hg0 : ‖g 0‖ ≤ 1 := by simpa [hgdef, expCurve_zero] using (norm_one_le (I := I))
  have hh0 : ‖h 0‖ ≤ 1 := by simpa [hhdef, expCurve_zero] using (norm_one_le (I := I))
  have hbound : ∀ᶠ n : ℕ in atTop, ‖g (t / n) ^ n - expCurve (X + Y) t‖ ≤
      Real.exp (K * |t|) * ((n : ℝ) * ‖g (t / n) - h (t / n)‖) := by
    filter_upwards [ht.eventually (eventually_norm_le hg), ht.eventually (eventually_norm_le hh),
      eventually_gt_atTop 0] with n hgn hhn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    set M : ℝ := 1 + K * |t / n|
    have hgM : ‖g (t / n)‖ ≤ M := hgn.trans (by simp only [M, K]; linarith)
    have hhM : ‖h (t / n)‖ ≤ M := hhn.trans (by simp only [M, K]; linarith)
    have hM1 : 1 ≤ M := by simp only [M]; have : 0 ≤ K * |t / n| := by positivity
                           linarith
    have hMn : M ^ (n - 1) ≤ Real.exp (K * |t|) := by
      calc M ^ (n - 1) ≤ M ^ n := pow_le_pow_right₀ hM1 (Nat.sub_le n 1)
        _ ≤ Real.exp (K * |t / n|) ^ n := by
            gcongr
            have := Real.add_one_le_exp (K * |t / n|)
            simp only [M]; linarith
        _ = Real.exp (K * |t|) := by
            rw [← Real.exp_nat_mul]
            congr 1
            rw [abs_div, Nat.abs_cast]
            field_simp
    have hpow : h (t / n) ^ n = expCurve (X + Y) t := by
      simp only [hhdef]
      rw [← expCurve_nat_mul]
      congr 1
      field_simp
    rw [← hpow]
    calc ‖g (t / n) ^ n - h (t / n) ^ n‖ ≤ n * M ^ (n - 1) * ‖g (t / n) - h (t / n)‖ :=
          norm_pow_sub_pow_le _ _ hgM hhM n
      _ ≤ n * Real.exp (K * |t|) * ‖g (t / n) - h (t / n)‖ := by gcongr
      _ = _ := by ring
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound ?_
  have := (tendsto_nat_mul_norm hf hf0 t).const_mul (Real.exp (K * |t|))
  rwa [mul_zero] at this

end Trotter

/-! ## Continuous representations of the unitary group and their derivatives -/

section Representation

variable {I : Type} [Fintype I] [DecidableEq I] {J : Type} [Fintype J] [DecidableEq J]

variable (I) in
/-- The unitary matrices. -/
def unitarySet : Set (Matrix I I ℂ) := {g | star g * g = 1}

/-- The skew-Hermitian matrices `X* = −X`. -/
def IsSkew (X : Matrix I I ℂ) : Prop := star X = -X

/-- **`π` is a continuous representation of the unitary group**: multiplicative and continuous on the unitary
matrices. -/
structure IsContRep (π : Matrix I I ℂ → Matrix J J ℂ) : Prop where
  map_one : π 1 = 1
  map_mul : ∀ g ∈ unitarySet I, ∀ h ∈ unitarySet I, π (g * h) = π g * π h
  continuousOn : ContinuousOn π (unitarySet I)

theorem mul_star_of_mem {g : Matrix I I ℂ} (hg : g ∈ unitarySet I) : g * star g = 1 :=
  mul_eq_one_comm.1 hg

theorem one_mem_unitarySet : (1 : Matrix I I ℂ) ∈ unitarySet I := by
  show star 1 * 1 = 1
  simp

theorem mul_mem_unitarySet {g h : Matrix I I ℂ} (hg : g ∈ unitarySet I) (hh : h ∈ unitarySet I) :
    g * h ∈ unitarySet I := by
  show star (g * h) * (g * h) = 1
  have hg' : star g * g = 1 := hg
  have hh' : star h * h = 1 := hh
  rw [star_mul, mul_assoc, ← mul_assoc (star g), hg', one_mul, hh']

theorem star_mem_unitarySet {g : Matrix I I ℂ} (hg : g ∈ unitarySet I) : star g ∈ unitarySet I := by
  show star (star g) * star g = 1
  rw [star_star]
  exact mul_star_of_mem hg

theorem pow_mem_unitarySet {g : Matrix I I ℂ} (hg : g ∈ unitarySet I) (n : ℕ) : g ^ n ∈ unitarySet I := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_unitarySet
  | succ n ih => rw [pow_succ]; exact mul_mem_unitarySet ih hg

theorem expCurve_mem {X : Matrix I I ℂ} (hX : IsSkew X) (t : ℝ) : expCurve X t ∈ unitarySet I :=
  (unitary_expCurve_iff X).2 hX t

theorem isSkew_zero : IsSkew (0 : Matrix I I ℂ) := by
  simp [IsSkew]

theorem isSkew_add {X Y : Matrix I I ℂ} (hX : IsSkew X) (hY : IsSkew Y) : IsSkew (X + Y) := by
  unfold IsSkew at *
  rw [star_add, hX, hY, neg_add]

theorem isSkew_smul (r : ℝ) {X : Matrix I I ℂ} (hX : IsSkew X) : IsSkew (r • X) := by
  unfold IsSkew at *
  rw [star_smul, hX, star_trivial, smul_neg]

theorem isSkew_neg {X : Matrix I I ℂ} (hX : IsSkew X) : IsSkew (-X) := by
  unfold IsSkew at *
  rw [star_neg, hX]

theorem isSkew_conj {g X : Matrix I I ℂ} (hX : IsSkew X) : IsSkew (g * X * star g) := by
  unfold IsSkew at *
  rw [star_mul, star_mul, star_star, hX]
  simp only [mul_neg, neg_mul, mul_assoc]

theorem isSkew_bracket {X Y : Matrix I I ℂ} (hX : IsSkew X) (hY : IsSkew Y) : IsSkew (X * Y - Y * X) := by
  unfold IsSkew at *
  rw [star_sub, star_mul, star_mul, hX, hY]
  noncomm_ring

theorem star_expCurve_of_skew {X : Matrix I I ℂ} (hX : IsSkew X) (t : ℝ) :
    star (expCurve X t) = expCurve (-X) t := by
  rw [star_expCurve, hX]

theorem expCurve_smul (X : Matrix I I ℂ) (r t : ℝ) : expCurve (r • X) t = expCurve X (t * r) := by
  unfold expCurve
  rw [smul_smul]

/-- `P exp(t X) Q = exp(t P X Q)` when `Q P = 1`. -/
theorem expCurve_conj {P Q : Matrix I I ℂ} (hQP : Q * P = 1) (X : Matrix I I ℂ) (t : ℝ) :
    P * expCurve X t * Q = expCurve (P * X * Q) t := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have h := eq_expCurve (c := fun t => P * expCurve X t * Q) (X := P * X * Q)
    (by simp only [expCurve_zero, mul_one, hPQ])
    (fun s t => by
      simp only [expCurve_add]
      calc P * (expCurve X s * expCurve X t) * Q = P * expCurve X s * (Q * P) * expCurve X t * Q := by
            rw [hQP, mul_one]; noncomm_ring
        _ = _ := by noncomm_ring)
    (by
      have := ((hasDerivAt_expCurve_zero X).const_mul P).mul_const Q
      exact this)
  exact congrFun h t

theorem IsContRep.map_pow {π : Matrix I I ℂ → Matrix J J ℂ} (hπ : IsContRep π) {g : Matrix I I ℂ}
    (hg : g ∈ unitarySet I) (n : ℕ) : π (g ^ n) = π g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hπ.map_one]
  | succ n ih => rw [pow_succ, pow_succ, hπ.map_mul _ (pow_mem_unitarySet hg n) _ hg, ih]

/-- **The derivative `dπ(X)`** of `π` in the direction `X`: the derivative at `0` of `t ↦ π(exp(t X))`. -/
noncomputable def dRep (π : Matrix I I ℂ → Matrix J J ℂ) (X : Matrix I I ℂ) : Matrix J J ℂ :=
  deriv (fun t => π (expCurve X t)) 0

variable {π : Matrix I I ℂ → Matrix J J ℂ}

theorem IsContRep.curve_zero (hπ : IsContRep π) (X : Matrix I I ℂ) : π (expCurve X 0) = 1 := by
  rw [expCurve_zero, hπ.map_one]

theorem IsContRep.curve_add (hπ : IsContRep π) {X : Matrix I I ℂ} (hX : IsSkew X) (s t : ℝ) :
    π (expCurve X (s + t)) = π (expCurve X s) * π (expCurve X t) := by
  rw [expCurve_add, hπ.map_mul _ (expCurve_mem hX s) _ (expCurve_mem hX t)]

theorem hasDerivAt_dRep (hπ : IsContRep π) {X : Matrix I I ℂ} (hX : IsSkew X) :
    HasDerivAt (fun t => π (expCurve X t)) (dRep π X) 0 := by
  have hc : Continuous (fun t => π (expCurve X t)) :=
    hπ.continuousOn.comp_continuous (continuous_expCurve X) (expCurve_mem hX)
  obtain ⟨D, hD⟩ := exists_hasDerivAt_of_continuous hc (hπ.curve_zero X) (hπ.curve_add hX)
  exact hD.differentiableAt.hasDerivAt

/-- **`π(exp(t X)) = exp(t dπ(X))`.** -/
theorem rep_expCurve (hπ : IsContRep π) {X : Matrix I I ℂ} (hX : IsSkew X) (t : ℝ) :
    π (expCurve X t) = expCurve (dRep π X) t :=
  congrFun (eq_expCurve (c := fun t => π (expCurve X t)) (hπ.curve_zero X) (hπ.curve_add hX)
    (hasDerivAt_dRep hπ hX)) t

theorem dRep_eq (hπ : IsContRep π) {X : Matrix I I ℂ} (hX : IsSkew X) {D : Matrix J J ℂ}
    (h : ∀ t, π (expCurve X t) = expCurve D t) : dRep π X = D := by
  have h1 := hasDerivAt_dRep hπ hX
  rw [show (fun t => π (expCurve X t)) = expCurve D from funext h] at h1
  exact h1.unique (hasDerivAt_expCurve_zero D)

/-- **`dπ(r X) = r dπ(X)`** for real `r`. -/
theorem dRep_smul (hπ : IsContRep π) (r : ℝ) {X : Matrix I I ℂ} (hX : IsSkew X) :
    dRep π (r • X) = r • dRep π X :=
  dRep_eq hπ (isSkew_smul r hX) fun t => by
    rw [expCurve_smul, rep_expCurve hπ hX, expCurve_smul]

theorem dRep_zero (hπ : IsContRep π) : dRep π (0 : Matrix I I ℂ) = 0 := by
  have := dRep_smul hπ 0 (isSkew_zero (I := I))
  rwa [zero_smul, zero_smul] at this

theorem dRep_neg (hπ : IsContRep π) {X : Matrix I I ℂ} (hX : IsSkew X) : dRep π (-X) = -dRep π X := by
  have := dRep_smul hπ (-1) hX
  rwa [neg_one_smul, neg_one_smul] at this

/-- **`dπ(X + Y) = dπ(X) + dπ(Y)`**, by the Lie product formula. -/
theorem dRep_add (hπ : IsContRep π) {X Y : Matrix I I ℂ} (hX : IsSkew X) (hY : IsSkew Y) :
    dRep π (X + Y) = dRep π X + dRep π Y := by
  apply dRep_eq hπ (isSkew_add hX hY)
  intro t
  have hmem : ∀ n : ℕ, (expCurve X (t / n) * expCurve Y (t / n)) ^ n ∈ unitarySet I := fun n =>
    pow_mem_unitarySet (mul_mem_unitarySet (expCurve_mem hX _) (expCurve_mem hY _)) n
  have h2 : Tendsto (fun n : ℕ => π ((expCurve X (t / n) * expCurve Y (t / n)) ^ n)) atTop
      (𝓝 (π (expCurve (X + Y) t))) :=
    (hπ.continuousOn _ (expCurve_mem (isSkew_add hX hY) t)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_trotter X Y t, Eventually.of_forall hmem⟩)
  have h3 : ∀ n : ℕ, π ((expCurve X (t / n) * expCurve Y (t / n)) ^ n) =
      (expCurve (dRep π X) (t / n) * expCurve (dRep π Y) (t / n)) ^ n := by
    intro n
    rw [hπ.map_pow (mul_mem_unitarySet (expCurve_mem hX _) (expCurve_mem hY _)),
      hπ.map_mul _ (expCurve_mem hX _) _ (expCurve_mem hY _), rep_expCurve hπ hX, rep_expCurve hπ hY]
  simp only [h3] at h2
  exact tendsto_nhds_unique h2 (tendsto_trotter _ _ t)

/-- **Equivariance**: `dπ(g X g*) = π(g) dπ(X) π(g*)` for unitary `g`. -/
theorem dRep_conj (hπ : IsContRep π) {g : Matrix I I ℂ} (hg : g ∈ unitarySet I) {X : Matrix I I ℂ}
    (hX : IsSkew X) : dRep π (g * X * star g) = π g * dRep π X * π (star g) := by
  have hg' : star g * g = 1 := hg
  have hπg : π (star g) * π g = 1 := by
    rw [← hπ.map_mul _ (star_mem_unitarySet hg) _ hg, hg', hπ.map_one]
  apply dRep_eq hπ (isSkew_conj hX)
  intro t
  rw [← expCurve_conj hg', hπ.map_mul _ (mul_mem_unitarySet hg (expCurve_mem hX t)) _ (star_mem_unitarySet hg),
    hπ.map_mul _ hg _ (expCurve_mem hX t), rep_expCurve hπ hX, expCurve_conj hπg]

end Representation

/-! ## The complexified derivative -/

section Decomposition

variable {I : Type}

/-- Every complex matrix is `A + i B` with `A* = −A` and `B* = −B`. -/
theorem decompose (Z : Matrix I I ℂ) :
    star ((1 / 2 : ℂ) • (Z - star Z)) = -((1 / 2 : ℂ) • (Z - star Z)) ∧
      star ((-Complex.I / 2) • (Z + star Z)) = -((-Complex.I / 2) • (Z + star Z)) ∧
      (1 / 2 : ℂ) • (Z - star Z) + Complex.I • ((-Complex.I / 2) • (Z + star Z)) = Z := by
  have hI : star (-Complex.I / 2) = Complex.I / 2 := by
    rw [Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [star_smul, star_sub, star_star, h2]
    module
  · rw [star_smul, star_add, star_star, hI]
    module
  · rw [smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
    rw [this]
    module

/-- The decomposition `A + i B` with `A* = −A` and `B* = −B` is unique. -/
theorem decompose_unique {A B A' B' : Matrix I I ℂ} (hA : star A = -A) (hB : star B = -B) (hA' : star A' = -A')
    (hB' : star B' = -B') (h : A + Complex.I • B = A' + Complex.I • B') : A = A' ∧ B = B' := by
  have hs : ∀ C D : Matrix I I ℂ, star C = -C → star D = -D → star (C + Complex.I • D) = -C + Complex.I • D := by
    intro C D hC hD
    rw [star_add, star_smul, hC, hD, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
  have h' := congrArg star h
  rw [hs A B hA hB, hs A' B' hA' hB'] at h'
  have e1 : (2 : ℂ) • A = (2 : ℂ) • A' := by
    have := congrArg₂ (· - ·) h h'
    rw [two_smul, two_smul]
    calc A + A = A + Complex.I • B - (-A + Complex.I • B) := by abel
      _ = A' + Complex.I • B' - (-A' + Complex.I • B') := this
      _ = A' + A' := by abel
  have e2 : (2 * Complex.I) • B = (2 * Complex.I) • B' := by
    have := congrArg₂ (· + ·) h h'
    rw [mul_smul, mul_smul, two_smul, two_smul]
    calc Complex.I • B + Complex.I • B = A + Complex.I • B + (-A + Complex.I • B) := by abel
      _ = A' + Complex.I • B' + (-A' + Complex.I • B') := this
      _ = Complex.I • B' + Complex.I • B' := by abel
  exact ⟨smul_right_injective _ two_ne_zero e1,
    smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero) e2⟩

/-- The skew-Hermitian part `A = (Z − Z*) / 2` of `Z = A + i B`. -/
noncomputable def rePart (Z : Matrix I I ℂ) : Matrix I I ℂ := (1 / 2 : ℂ) • (Z - star Z)

/-- The skew-Hermitian matrix `B = −i (Z + Z*) / 2` of `Z = A + i B`. -/
noncomputable def imPart (Z : Matrix I I ℂ) : Matrix I I ℂ := (-Complex.I / 2) • (Z + star Z)

theorem isSkew_rePart (Z : Matrix I I ℂ) : star (rePart Z) = -rePart Z := (decompose Z).1

theorem isSkew_imPart (Z : Matrix I I ℂ) : star (imPart Z) = -imPart Z := (decompose Z).2.1

theorem rePart_add_imPart (Z : Matrix I I ℂ) : rePart Z + Complex.I • imPart Z = Z := (decompose Z).2.2

theorem rePart_imPart_of_eq {A B : Matrix I I ℂ} (hA : star A = -A) (hB : star B = -B) :
    rePart (A + Complex.I • B) = A ∧ imPart (A + Complex.I • B) = B :=
  decompose_unique (isSkew_rePart _) (isSkew_imPart _) hA hB (rePart_add_imPart _)

end Decomposition

section Complexified

variable {I : Type} [Fintype I] [DecidableEq I] {J : Type} [Fintype J] [DecidableEq J]
  {π : Matrix I I ℂ → Matrix J J ℂ}

/-- **The complexified derivative** `dπ(Z) = dπ(A) + i dπ(B)` for `Z = A + i B`, `A`, `B` skew-Hermitian. -/
noncomputable def dC (π : Matrix I I ℂ → Matrix J J ℂ) (Z : Matrix I I ℂ) : Matrix J J ℂ :=
  dRep π (rePart Z) + Complex.I • dRep π (imPart Z)

theorem dC_eq {A B : Matrix I I ℂ} (hA : IsSkew A) (hB : IsSkew B) :
    dC π (A + Complex.I • B) = dRep π A + Complex.I • dRep π B := by
  obtain ⟨e1, e2⟩ := rePart_imPart_of_eq hA hB
  rw [dC, e1, e2]

theorem dC_of_skew (hπ : IsContRep π) {X : Matrix I I ℂ} (hX : IsSkew X) : dC π X = dRep π X := by
  have := dC_eq (π := π) hX isSkew_zero
  rwa [smul_zero, add_zero, dRep_zero hπ, smul_zero, add_zero] at this

theorem rePart_add (Z W : Matrix I I ℂ) : rePart (Z + W) = rePart Z + rePart W := by
  unfold rePart
  rw [star_add]
  module

theorem imPart_add (Z W : Matrix I I ℂ) : imPart (Z + W) = imPart Z + imPart W := by
  unfold imPart
  rw [star_add]
  module

theorem rePart_smul (r : ℝ) (Z : Matrix I I ℂ) : rePart (r • Z) = r • rePart Z := by
  unfold rePart
  rw [star_smul, star_trivial, ← smul_sub, smul_comm]

theorem imPart_smul (r : ℝ) (Z : Matrix I I ℂ) : imPart (r • Z) = r • imPart Z := by
  unfold imPart
  rw [star_smul, star_trivial, ← smul_add, smul_comm]

theorem rePart_I (Z : Matrix I I ℂ) : rePart (Complex.I • Z) = -imPart Z := by
  unfold rePart imPart
  rw [star_smul, Complex.star_def, Complex.conj_I]
  module

theorem imPart_I (Z : Matrix I I ℂ) : imPart (Complex.I • Z) = rePart Z := by
  unfold rePart imPart
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]

theorem dC_add (hπ : IsContRep π) (Z W : Matrix I I ℂ) : dC π (Z + W) = dC π Z + dC π W := by
  unfold dC
  rw [rePart_add, imPart_add, dRep_add hπ (isSkew_rePart Z) (isSkew_rePart W),
    dRep_add hπ (isSkew_imPart Z) (isSkew_imPart W), smul_add]
  abel

theorem dC_smul_real (hπ : IsContRep π) (r : ℝ) (Z : Matrix I I ℂ) : dC π (r • Z) = r • dC π Z := by
  unfold dC
  rw [rePart_smul, imPart_smul, dRep_smul hπ r (isSkew_rePart Z), dRep_smul hπ r (isSkew_imPart Z), smul_add,
    smul_comm Complex.I r]

theorem dC_I (hπ : IsContRep π) (Z : Matrix I I ℂ) : dC π (Complex.I • Z) = Complex.I • dC π Z := by
  unfold dC
  rw [rePart_I, imPart_I, dRep_neg hπ (isSkew_imPart Z), smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

theorem smul_eq_re_im {E : Type*} [AddCommGroup E] [Module ℂ E] (c : ℂ) (Z : E) :
    c • Z = c.re • Z + c.im • (Complex.I • Z) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem dC_smul (hπ : IsContRep π) (c : ℂ) (Z : Matrix I I ℂ) : dC π (c • Z) = c • dC π Z := by
  rw [smul_eq_re_im c Z, dC_add hπ, dC_smul_real hπ, dC_smul_real hπ, dC_I hπ, ← smul_eq_re_im]

/-- **The complexified derivative is complex linear.** -/
noncomputable def dCLin (hπ : IsContRep π) : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ where
  toFun := dC π
  map_add' := dC_add hπ
  map_smul' := dC_smul hπ

theorem dCLin_apply (hπ : IsContRep π) (Z : Matrix I I ℂ) : dCLin hπ Z = dC π Z := rfl

/-- **`dπ([Y, X]) = [dπ(Y), dπ(X)]`** for skew-Hermitian `X`, `Y`: differentiate the equivariance
`dπ(exp(s Y) X exp(−s Y)) = exp(s dπ(Y)) dπ(X) exp(−s dπ(Y))` at `s = 0`. -/
theorem dRep_bracket (hπ : IsContRep π) {X Y : Matrix I I ℂ} (hX : IsSkew X) (hY : IsSkew Y) :
    dRep π (Y * X - X * Y) = dRep π Y * dRep π X - dRep π X * dRep π Y := by
  let L : Matrix I I ℂ →L[ℝ] Matrix J J ℂ := (LinearMap.toContinuousLinearMap (dCLin hπ)).restrictScalars ℝ
  have hL : ∀ Z, L Z = dC π Z := fun Z => rfl
  set C : ℝ → Matrix I I ℂ := fun s => expCurve Y s * X * expCurve (-Y) s with hCdef
  have hC : HasDerivAt C (Y * X - X * Y) 0 := by
    have := ((hasDerivAt_expCurve_zero Y).mul_const X).mul (hasDerivAt_expCurve_zero (-Y))
    simp only [expCurve_zero, mul_one, one_mul] at this
    refine this.congr_deriv ?_
    noncomm_ring
  have h1 : HasDerivAt (fun s => L (C s)) (L (Y * X - X * Y)) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hC
  have hLC : ∀ s, L (C s) = expCurve (dRep π Y) s * dRep π X * expCurve (-dRep π Y) s := by
    intro s
    have hs : star (expCurve Y s) = expCurve (-Y) s := star_expCurve_of_skew hY s
    have hCs : C s = expCurve Y s * X * star (expCurve Y s) := by rw [hs]
    rw [hL, hCs, dC_of_skew hπ (isSkew_conj hX), dRep_conj hπ (expCurve_mem hY s) hX, hs, rep_expCurve hπ hY,
      rep_expCurve hπ (isSkew_neg hY), dRep_neg hπ hY]
  have h2 : HasDerivAt (fun s => L (C s)) (dRep π Y * dRep π X - dRep π X * dRep π Y) 0 := by
    rw [show (fun s => L (C s)) = fun s => expCurve (dRep π Y) s * dRep π X * expCurve (-dRep π Y) s from
      funext hLC]
    have := ((hasDerivAt_expCurve_zero (dRep π Y)).mul_const (dRep π X)).mul
      (hasDerivAt_expCurve_zero (-dRep π Y))
    simp only [expCurve_zero, mul_one, one_mul] at this
    refine this.congr_deriv ?_
    noncomm_ring
  have := h1.unique h2
  rwa [hL, dC_of_skew hπ (isSkew_bracket hY hX)] at this

theorem bracket_expand {R : Type*} [Ring R] [Algebra ℂ R] (a b c d : R) :
    (a + Complex.I • b) * (c + Complex.I • d) - (c + Complex.I • d) * (a + Complex.I • b) =
      (a * c - c * a) + Complex.I • (a * d - d * a) + Complex.I • (b * c - c * b) - (b * d - d * b) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul]
  abel

theorem dC_bracket_aux (hπ : IsContRep π) {A B C D : Matrix I I ℂ} (hA : IsSkew A) (hB : IsSkew B) (hC : IsSkew C)
    (hD : IsSkew D) :
    dC π ((A + Complex.I • B) * (C + Complex.I • D) - (C + Complex.I • D) * (A + Complex.I • B)) =
      dC π (A + Complex.I • B) * dC π (C + Complex.I • D) - dC π (C + Complex.I • D) * dC π (A + Complex.I • B) := by
  rw [dC_eq hA hB, dC_eq hC hD, bracket_expand, bracket_expand, ← dCLin_apply hπ, map_sub, map_add, map_add,
    map_smul, map_smul, dCLin_apply, dCLin_apply, dCLin_apply, dCLin_apply,
    dC_of_skew hπ (isSkew_bracket hA hC), dC_of_skew hπ (isSkew_bracket hA hD),
    dC_of_skew hπ (isSkew_bracket hB hC), dC_of_skew hπ (isSkew_bracket hB hD),
    dRep_bracket hπ hC hA, dRep_bracket hπ hD hA, dRep_bracket hπ hC hB, dRep_bracket hπ hD hB]

/-- **`dπ([Z, W]) = [dπ(Z), dπ(W)]`** for all complex matrices. -/
theorem dC_bracket (hπ : IsContRep π) (Z W : Matrix I I ℂ) :
    dC π (Z * W - W * Z) = dC π Z * dC π W - dC π W * dC π Z := by
  have := dC_bracket_aux hπ (isSkew_rePart Z) (isSkew_imPart Z) (isSkew_rePart W) (isSkew_imPart W)
  rwa [rePart_add_imPart, rePart_add_imPart] at this

end Complexified

end TheoryLayer.Proofs.LieAlgebra
