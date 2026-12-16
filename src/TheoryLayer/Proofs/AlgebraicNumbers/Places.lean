import Mathlib

/-!
# `ℓ`-adic absolute values on `ℂ` (Mathlib only)

Untrusted proof code, about Mathlib's objects only; used by `TheoryLayer.Proofs.AlgebraicNumbers`.

* `nonempty_ringEquiv_padicAlgCl`: `ℂ` is isomorphic, as a field, to the algebraic closure `PadicAlgCl p` of `ℚ_[p]`:
  both are algebraically closed of characteristic `0` and have the cardinality of the continuum
  (`IsAlgClosed.ringEquiv_of_equiv_of_charZero`; `#ℚ_[p] ≤ 𝔠` since `ℚ_[p]` is a quotient of a set of sequences of
  rationals).
* `exists_padicAbsoluteValue`: for every prime `p` there is a nonarchimedean absolute value `w` on `ℂ` with
  `w p = 1/p`: the norm of `PadicAlgCl p` (Mathlib's spectral norm extending the `p`-adic norm), pulled back to `ℂ`.
* `exists_forall_absoluteValue_eq_one`: a non-zero complex number algebraic over `ℤ` has absolute value `1` for every
  nonarchimedean absolute value `w` on `ℂ` with `w p < 1` for a prime `p` larger than a bound depending only on the
  number (the bound exceeds the leading and the trailing coefficient of a polynomial with integer coefficients that
  vanishes at the number).
-/

namespace TheoryLayer.Proofs.AlgebraicNumbers

open Cardinal Polynomial

/-! ## `ℂ` is isomorphic to the algebraic closure of `ℚ_[p]` -/

/-- `ℚ_[p]` has at most the cardinality of the continuum. -/
theorem padic_card_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  have h1 : #(CauSeq.Completion.Cauchy (padicNorm p)) ≤ #(CauSeq ℚ (padicNorm p)) :=
    Cardinal.mk_le_of_surjective (f := Quotient.mk _) Quotient.mk_surjective
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℚ, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  exact h1.trans (h2.trans h3.le)

/-- The algebraic closure of `ℚ_[p]` has the cardinality of the continuum. -/
theorem padicAlgCl_card (p : ℕ) [Fact p.Prime] : #(PadicAlgCl p) = 𝔠 :=
  le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le (padic_card_le p) Cardinal.aleph0_le_continuum))
    (continuum_le_cardinal_of_module ℚ_[p] (PadicAlgCl p))

/-- **`ℂ` is isomorphic, as a field, to the algebraic closure of `ℚ_[p]`.** -/
theorem nonempty_ringEquiv_padicAlgCl (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (by rw [Cardinal.mk_complex, padicAlgCl_card]))

/-- **Existence of `p`-adic absolute values on `ℂ`**: for a prime `p` there is a nonarchimedean absolute value `w` on
`ℂ` with `w p = 1/p`. -/
theorem exists_padicAbsoluteValue (p : ℕ) [Fact p.Prime] :
    ∃ w : AbsoluteValue ℂ ℝ, IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹ := by
  obtain ⟨φ⟩ := nonempty_ringEquiv_padicAlgCl p
  let w : AbsoluteValue ℂ ℝ :=
    { toFun := fun z => ‖φ z‖
      map_mul' := fun x y => by simp only [map_mul, norm_mul]
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp only [norm_eq_zero, EmbeddingLike.map_eq_zero_iff]
      add_le' := fun x y => by simp only [map_add]; exact norm_add_le _ _ }
  refine ⟨w, fun x y => ?_, ?_⟩
  · show ‖φ (x + y)‖ ≤ max ‖φ x‖ ‖φ y‖
    rw [map_add]
    exact PadicAlgCl.isNonarchimedean p _ _
  · show ‖φ (p : ℂ)‖ = (p : ℝ)⁻¹
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]

/-! ## Algebraic numbers are units at almost all places -/

section Units

variable {w : AbsoluteValue ℂ ℝ}

/-- A nonarchimedean absolute value is at most `1` on the integers. -/
theorem intCast_le_one (hw : IsNonarchimedean w) (n : ℤ) : w n ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)

/-- For a nonarchimedean absolute value, a finite sum of terms of absolute value `< B` has absolute value `< B`. -/
theorem sum_lt_of_forall_lt (hw : IsNonarchimedean w) {ι : Type*} (s : Finset ι) (f : ι → ℂ) {B : ℝ} (hB : 0 < B)
    (h : ∀ i ∈ s, w (f i) < B) : w (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hw _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A nonarchimedean absolute value is `1` at an integer which the prime `p` does not divide, if `w p < 1`. -/
theorem eq_one_of_not_dvd (hw : IsNonarchimedean w) {p : ℕ} (hp : p.Prime) (hwp : w p < 1) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) : w c = 1 := by
  obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hc
  have huv' : (u : ℂ) * (p : ℂ) + (v : ℂ) * (c : ℂ) = 1 := by exact_mod_cast huv
  have h1 : (1 : ℝ) ≤ max (w (u * p)) (w (v * c)) := by
    rw [← map_one w, ← huv']
    exact hw _ _
  have hu : w ((u : ℂ) * p) < 1 := by
    rw [map_mul]
    calc w u * w p ≤ 1 * w p := mul_le_mul_of_nonneg_right (intCast_le_one hw u) (w.nonneg _)
      _ < 1 := by rw [one_mul]; exact hwp
  have hv : w ((v : ℂ) * c) ≤ w c := by
    rw [map_mul]
    calc w v * w c ≤ 1 * w c := mul_le_mul_of_nonneg_right (intCast_le_one hw v) (w.nonneg _)
      _ = w c := one_mul _
  refine le_antisymm (intCast_le_one hw c) ?_
  rcases le_max_iff.1 h1 with h | h
  · exact absurd h (not_le.2 hu)
  · exact h.trans hv

/-- A root of a polynomial with integer coefficients whose leading coefficient has absolute value `1` has absolute
value at most `1`, for a nonarchimedean absolute value. -/
theorem le_one_of_aeval_eq_zero (hw : IsNonarchimedean w) {P : ℤ[X]} (hlead : w (P.leadingCoeff : ℂ) = 1)
    {x : ℂ} (hx : aeval x P = 0) : w x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set n := P.natDegree
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hx
  simp only [zsmul_eq_mul] at hx
  have h1 : (P.coeff n : ℂ) * x ^ n = -∑ i ∈ Finset.range n, (P.coeff i : ℂ) * x ^ i := by
    linear_combination hx
  have h2 : w ((P.coeff n : ℂ) * x ^ n) = w x ^ n := by
    rw [map_mul, map_pow, show P.coeff n = P.leadingCoeff from rfl, hlead, one_mul]
  have h3 : w (∑ i ∈ Finset.range n, (P.coeff i : ℂ) * x ^ i) < w x ^ n := by
    apply sum_lt_of_forall_lt hw _ _ (pow_pos (by linarith) n)
    intro i hi
    rw [map_mul, map_pow]
    calc w (P.coeff i) * w x ^ i ≤ 1 * w x ^ i :=
          mul_le_mul_of_nonneg_right (intCast_le_one hw _) (pow_nonneg (w.nonneg x) i)
      _ < w x ^ n := by rw [one_mul]; exact pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  rw [h1, AbsoluteValue.map_neg] at h2
  linarith

/-- **A non-zero algebraic number is a unit at almost all places**: there is a bound `X` such that `w z = 1` for
every nonarchimedean absolute value `w` on `ℂ` with `w p < 1` for a prime `p > X`. -/
theorem exists_forall_absoluteValue_eq_one {z : ℂ} (hz : IsAlgebraic ℤ z) (hz0 : z ≠ 0) :
    ∃ X : ℕ, ∀ p : ℕ, p.Prime → X < p → ∀ w : AbsoluteValue ℂ ℝ, IsNonarchimedean w → w p < 1 → w z = 1 := by
  obtain ⟨P, hP0, hPz⟩ := hz
  refine ⟨max P.leadingCoeff.natAbs P.trailingCoeff.natAbs, fun p hp hX w hw hwp => ?_⟩
  have hndvd : ∀ c : ℤ, c ≠ 0 → c.natAbs < p → ¬ (p : ℤ) ∣ c := fun c hc hlt hdvd => by
    have h := Int.natAbs_dvd_natAbs.2 hdvd
    rw [Int.natAbs_natCast] at h
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hc) h) (by omega)
  have ha : w (P.leadingCoeff : ℂ) = 1 :=
    eq_one_of_not_dvd hw hp hwp (hndvd _ (leadingCoeff_ne_zero.2 hP0) (by omega))
  have hb : w (P.trailingCoeff : ℂ) = 1 :=
    eq_one_of_not_dvd hw hp hwp (hndvd _ (trailingCoeff_nonzero_iff_nonzero.2 hP0) (by omega))
  have h1 : w z ≤ 1 := le_one_of_aeval_eq_zero hw ha hPz
  have h2 : w z⁻¹ ≤ 1 := by
    refine le_one_of_aeval_eq_zero hw (P := P.reverse) (by rwa [reverse_leadingCoeff]) ?_
    let _ := invertibleOfNonzero hz0
    have h := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z P).2 (by rwa [← aeval_def])
    rwa [aeval_def, ← invOf_eq_inv]
  have h3 : w z * w z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
  nlinarith [w.nonneg z, w.nonneg z⁻¹]

end Units

end TheoryLayer.Proofs.AlgebraicNumbers
