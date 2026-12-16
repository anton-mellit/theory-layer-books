import Mathlib

/-!
# Partial derivatives on `ι → ℝ` (Mathlib only)

Untrusted proof code, used by `TheoryLayer.Proofs.Calculus`. No book is involved here. On an open subset of `ι → ℝ`, with `ι`
finite, a function with continuous partial derivatives is differentiable (`hasFDerivAt_of_partials`), and a function is
of class `C^(n+1)` if and only if its partial derivatives exist and are of class `C^n`
(`contDiffOn_succ_iff_partials`).
-/

namespace TheoryLayer.Proofs.Calculus

open scoped ContDiff _root_.Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One step of the telescoping argument: changing the coordinates in `S` one at a time. -/
theorem partials_bound {g : (ι → ℝ) → ℝ} {p : ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {δ ε : ℝ}
    (hp : ∀ i, ∀ z ∈ Metric.ball x δ, HasDerivAt (fun t => g (Function.update z i t)) (p i z) (z i))
    (hε : ∀ i, ∀ z ∈ Metric.ball x δ, |p i z - p i x| ≤ ε) (S : Finset ι) :
    ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, (∀ j, j ∉ S → y j = z j) →
      |g y - g z - ∑ i ∈ S, p i x * (y i - z i)| ≤ ε * ∑ i ∈ S, |y i - z i| := by
  induction S using Finset.induction_on with
  | empty =>
    intro y _ z _ h
    have : y = z := funext fun j => h j (Finset.notMem_empty j)
    simp [this]
  | insert a S ha ih =>
    intro y hy z hz h
    have hδ : 0 < δ := Metric.pos_of_mem_ball hy
    have hball : ∀ t ∈ Metric.ball (x a) δ, Function.update z a t ∈ Metric.ball x δ := by
      intro t ht
      rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hz ⊢
      intro j
      by_cases hj : j = a
      · subst hj; simpa using ht
      · simpa [Function.update_of_ne hj] using hz j
    have hya : y a ∈ Metric.ball (x a) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hy
      exact hy a
    have hza : z a ∈ Metric.ball (x a) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hz
      exact hz a
    have hw := hball (y a) hya
    have h1 := ih y hy (Function.update z a (y a)) hw (by
      intro j hj
      by_cases hja : j = a
      · subst hja; simp
      · rw [Function.update_of_ne hja]
        exact h j (by simp [hja, hj]))
    have hS : ∀ i ∈ S, Function.update z a (y a) i = z i := fun i hi =>
      Function.update_of_ne (fun hia => by subst hia; exact ha hi) _ _
    have e1 : ∑ i ∈ S, p i x * (y i - Function.update z a (y a) i) = ∑ i ∈ S, p i x * (y i - z i) :=
      Finset.sum_congr rfl fun i hi => by rw [hS i hi]
    have e2 : ∑ i ∈ S, |y i - Function.update z a (y a) i| = ∑ i ∈ S, |y i - z i| :=
      Finset.sum_congr rfl fun i hi => by rw [hS i hi]
    rw [e1, e2] at h1
    -- the step in the direction `a`
    have h2 : |g (Function.update z a (y a)) - g z - p a x * (y a - z a)| ≤ ε * |y a - z a| := by
      have hd : ∀ t ∈ Metric.ball (x a) δ,
          HasDerivWithinAt (fun t => g (Function.update z a t) - p a x * t)
            (p a (Function.update z a t) - p a x) (Metric.ball (x a) δ) t := by
        intro t ht
        have := hp a _ (hball t ht)
        simp only [Function.update_idem, Function.update_self] at this
        have h3 := this.sub ((hasDerivAt_id' t).const_mul (p a x))
        rw [mul_one] at h3
        exact h3.hasDerivWithinAt
      have := (convex_ball (x a) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun t ht => hε a _ (hball t ht)) hza hya
      simp only [Function.update_eq_self, Real.norm_eq_abs] at this
      calc |g (Function.update z a (y a)) - g z - p a x * (y a - z a)|
          = |g (Function.update z a (y a)) - p a x * y a - (g z - p a x * z a)| := by
            congr 1; ring
        _ ≤ ε * |y a - z a| := this
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc |g y - g z - (p a x * (y a - z a) + ∑ i ∈ S, p i x * (y i - z i))|
        = |(g y - g (Function.update z a (y a)) - ∑ i ∈ S, p i x * (y i - z i)) +
            (g (Function.update z a (y a)) - g z - p a x * (y a - z a))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε * ∑ i ∈ S, |y i - z i| + ε * |y a - z a| := add_le_add h1 h2
      _ = ε * (|y a - z a| + ∑ i ∈ S, |y i - z i|) := by ring

/-- **A function with continuous partial derivatives on an open subset of `ι → ℝ` is differentiable**, and its
derivative is given by the partial derivatives. -/
theorem hasFDerivAt_of_partials {U : Set (ι → ℝ)} (hU : IsOpen U) {g : (ι → ℝ) → ℝ} {p : ι → (ι → ℝ) → ℝ}
    (hp : ∀ i, ∀ x ∈ U, HasDerivAt (fun t => g (Function.update x i t)) (p i x) (x i))
    (hc : ∀ i, ContinuousOn (p i) U) {x : ι → ℝ} (hx : x ∈ U) :
    HasFDerivAt g (∑ i, p i x • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  set ε : ℝ := c / (Fintype.card ι + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hev : ∀ᶠ z in 𝓝 x, z ∈ U ∧ ∀ i, |p i z - p i x| ≤ ε := by
    refine (hU.eventually_mem hx).and (Filter.eventually_all.2 fun i => ?_)
    have : ∀ᶠ z in 𝓝 x, p i z ∈ Metric.ball (p i x) ε :=
      ((hc i).continuousAt (hU.mem_nhds hx)).eventually_mem (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with z hz
    rw [Metric.mem_ball, Real.dist_eq] at hz
    exact hz.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have key := partials_bound (g := g) (p := p) (x := x) (δ := δ) (ε := ε)
    (fun i z hz => hp i z (hball z hz).1) (fun i z hz => (hball z hz).2 i) Finset.univ
    y hy x (Metric.mem_ball_self hδ) (fun j hj => absurd (Finset.mem_univ j) hj)
  have hsum : ∑ i, |y i - x i| ≤ Fintype.card ι * ‖y - x‖ := by
    calc ∑ i, |y i - x i| ≤ ∑ _i : ι, ‖y - x‖ :=
          Finset.sum_le_sum fun i _ => by
            simpa using norm_le_pi_norm (y - x) i
      _ = Fintype.card ι * ‖y - x‖ := by simp
  have hval : (∑ i, p i x • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) (y - x) =
      ∑ i, p i x * (y i - x i) := by
    simp
  rw [hval, Real.norm_eq_abs]
  calc |g y - g x - ∑ i, p i x * (y i - x i)| ≤ ε * ∑ i, |y i - x i| := key
    _ ≤ ε * (Fintype.card ι * ‖y - x‖) := by gcongr
    _ ≤ c * ‖y - x‖ := by
      have : ε * (Fintype.card ι : ℝ) ≤ c := by
        rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith [norm_nonneg (y - x)]

/-- **On an open subset of `ι → ℝ`, a function is of class `C^(n+1)` if and only if all its partial derivatives exist
and are of class `C^n`.** -/
theorem contDiffOn_succ_iff_partials {U : Set (ι → ℝ)} (hU : IsOpen U) (g : (ι → ℝ) → ℝ) (n : ℕ) :
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g U ↔
      ∀ i, ∃ p : (ι → ℝ) → ℝ,
        (∀ x ∈ U, HasDerivAt (fun t => g (Function.update x i t)) (p x) (x i)) ∧ ContDiffOn ℝ n p U := by
  have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  constructor
  · rintro ⟨hd, -, hc⟩ i
    refine ⟨fun x => fderiv ℝ g x (Pi.single i 1), fun x hx => ?_, hc.clm_apply contDiffOn_const⟩
    have h1 : HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact ((hd x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    exact h1.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  · intro h
    choose p hp hc using h
    have hf : ∀ x ∈ U, HasFDerivAt g (∑ i, p i x • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x :=
      fun x hx => hasFDerivAt_of_partials hU hp (fun i => (hc i).continuousOn) hx
    refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have : ContDiffOn ℝ n (fun x => ∑ i, p i x • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) U :=
      ContDiffOn.sum fun i _ => (hc i).smul contDiffOn_const
    exact this.congr fun x hx => (hf x hx).fderiv

end TheoryLayer.Proofs.Calculus
