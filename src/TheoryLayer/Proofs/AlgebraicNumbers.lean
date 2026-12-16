import Mathlib
import TheoryLayer.Books.AlgebraicNumbers
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.Representations
import TheoryLayer.Proofs.Arithmetic
import TheoryLayer.Proofs.AlgebraicNumbers.Places

/-!
# Proofs for the book `TheoryLayer.Books.AlgebraicNumbers`

Untrusted proof code. The book assumes the claims of the books `Fields` and `Arithmetic`; they are provided from their
proofs. Everything is transported to Mathlib along the ring isomorphism `complexEquiv N : N.C ≃+* ℂ` (from
`TheoryLayer.Proofs.Representations`), `intEquiv N.Z : N.Z ≃+*o ℤ` and `realEquiv N.R : N.R ≃+*o ℝ`.

**Bridges** (the book's notions are Mathlib's):

* `complexEquiv_toC`: `complexEquiv N (toC N n) = intEquiv N.Z n`; `complexEquiv_conj`: conjugation is `star`;
* `complexEquiv_sum`: the book's finite sums of complex numbers are Mathlib's;
* `isRational_iff`: `IsRational N z ↔ ∃ r : ℚ, complexEquiv N z = r`;
* `isAlgebraic_iff`: `IsAlgebraic N z ↔ IsAlgebraic ℤ (complexEquiv N z)`, and `isAlgebraic_iff_rat` (over `ℚ`);
* `isAutomorphism_iff`: `IsAutomorphism N σ ↔ ∃ τ : ℂ ≃+* ℂ, ∀ z, complexEquiv N (σ z) = τ (complexEquiv N z)`;
* `isAdicAbsoluteValue_iff`: `v` is an `ℓ`-adic absolute value if and only if `ℓ` is a prime and
  `realEquiv N.R ∘ v = w ∘ complexEquiv N` for a nonarchimedean `w : AbsoluteValue ℂ ℝ` with `w ℓ = 1/ℓ`.

The claims: closure properties from Mathlib's `IsAlgebraic.add`, `.mul`, `.neg`, `.inv` and `IsAlgebraic.algHom`;
existence of `ℓ`-adic absolute values from `ℂ ≅ PadicAlgCl ℓ` (`exists_padicAbsoluteValue`); almost all places are
units from `exists_forall_absoluteValue_eq_one`.
-/

namespace TheoryLayer.Proofs.AlgebraicNumbers

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.UnitaryGroup (conj)
open TheoryLayer.Arithmetic (IsPrime)
open TheoryLayer.AlgebraicNumbers (toC IsNatPowers IsRational IsAlgebraic IsAutomorphism IsAdicAbsoluteValue)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup1 (conj_add conj_conj conj_zero)
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_conj)
open TheoryLayer.Proofs.Representations (complexEquiv)
open TheoryLayer.Proofs.Arithmetic (intEquiv_injective intEquiv_intEquiv_symm
  intEquiv_nonneg_iff intEquiv_lt_iff realEquiv_cast isPrime_iff)
open TheoryLayer.Proofs.ExpLog (realEquiv_injective)
open Polynomial

section Bridges

variable {N : NumberSystem}

/-! ## The book's complex numbers and Mathlib's -/

/-- `complexEquiv N` is the map `complexHom N` (real and imaginary parts transported along `realEquiv N.R`). -/
theorem complexEquiv_apply (z : N.C) : complexEquiv N z = complexHom N z := rfl

theorem complexEquiv_injective : Function.Injective (complexEquiv N) := EquivLike.injective _

theorem complexEquiv_symm_apply (x : ℂ) : complexEquiv N ((complexEquiv N).symm x) = x :=
  (complexEquiv N).apply_symm_apply x

/-- **Bridge: the integers in the book's complex numbers.** -/
theorem complexEquiv_toC (n : N.Z) : complexEquiv N (toC N n) = (intEquiv N.Z n : ℂ) := by
  apply Complex.ext
  · show realEquiv N.R (N.cast n) = ((intEquiv N.Z n : ℤ) : ℂ).re
    rw [realEquiv_cast, Complex.intCast_re]
  · show realEquiv N.R (0 : N.R) = ((intEquiv N.Z n : ℤ) : ℂ).im
    rw [map_zero, Complex.intCast_im]

/-- **Bridge: the book's conjugation is complex conjugation.** -/
theorem complexEquiv_conj (z : N.C) : complexEquiv N (conj z) = star (complexEquiv N z) := complexHom_conj N z

/-- **Bridge: the book's finite sums of complex numbers are Mathlib's.** -/
theorem complexEquiv_sum {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] (f : I → N.C) :
    complexEquiv N (TheoryLayer.Fields.sum f) = ∑ i, complexEquiv N (f i) := by
  rw [sum_eq_sum, map_sum]

/-- The book's powers `q k = zᵏ` at the natural numbers are Mathlib's powers. -/
theorem isNatPowers_natCast {z : N.C} {q : N.Z → N.C} (h : IsNatPowers N z q) (k : ℕ) : q k = z ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, pow_zero]; exact h.1
  | succ k ih => rw [Nat.cast_succ, pow_succ, ← ih]; exact h.2 k (Nat.cast_nonneg (α := N.Z) k)

/-- The powers `zᵏ`, `k ≥ 0`, in the book's sense. -/
theorem isNatPowers_pow (z : N.C) : IsNatPowers N z fun m => z ^ (intEquiv N.Z m).toNat := by
  refine ⟨?_, fun m hm => ?_⟩
  · show z ^ (intEquiv N.Z 0).toNat = 1
    rw [map_zero, Int.toNat_zero, pow_zero]
  · show z ^ (intEquiv N.Z (m + 1)).toNat = z ^ (intEquiv N.Z m).toNat * z
    have hm' : 0 ≤ intEquiv N.Z m := (intEquiv_nonneg_iff m).1 hm
    rw [map_add, map_one, show (intEquiv N.Z m + 1).toNat = (intEquiv N.Z m).toNat + 1 by omega, pow_succ]

/-! ## Rational and algebraic numbers -/

/-- **Bridge: the book's rational numbers are Mathlib's.** -/
theorem isRational_iff (z : N.C) : IsRational N z ↔ ∃ r : ℚ, complexEquiv N z = r := by
  constructor
  · rintro ⟨m, n, hn, h⟩
    have hn : n ≠ 0 := hn
    have h : toC N n * z = toC N m := h
    have hn' : (intEquiv N.Z n : ℂ) ≠ 0 := by
      rw [Int.cast_ne_zero]
      intro h0
      exact hn (intEquiv_injective (by rw [h0, map_zero]))
    have h' := congrArg (complexEquiv N) h
    rw [map_mul, complexEquiv_toC, complexEquiv_toC] at h'
    refine ⟨(intEquiv N.Z m : ℚ) / (intEquiv N.Z n : ℚ), ?_⟩
    push_cast
    rw [eq_div_iff hn', mul_comm, h']
  · rintro ⟨r, hr⟩
    refine ⟨(intEquiv N.Z).symm r.num, (intEquiv N.Z).symm (r.den : ℤ), fun h0 => ?_, ?_⟩
    · have h1 := congrArg (intEquiv N.Z) h0
      rw [intEquiv_intEquiv_symm] at h1
      have h2 : ((r.den : ℤ) : ℤ) = 0 := h1.trans (map_zero _)
      exact r.den_nz (by exact_mod_cast h2)
    · show toC N ((intEquiv N.Z).symm (r.den : ℤ)) * z = toC N ((intEquiv N.Z).symm r.num)
      apply complexEquiv_injective
      rw [map_mul, complexEquiv_toC, complexEquiv_toC, intEquiv_intEquiv_symm, intEquiv_intEquiv_symm, hr]
      have hd : ((r.den : ℤ) : ℂ) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      push_cast at hd ⊢
      field_simp

/-- **Bridge: the book's algebraic numbers are Mathlib's** (algebraic over `ℤ`). -/
theorem isAlgebraic_iff (z : N.C) : IsAlgebraic N z ↔ _root_.IsAlgebraic ℤ (complexEquiv N z) := by
  classical
  constructor
  · rintro ⟨I, hI, e, c, q, hq, he, he0, ⟨i0, hc0⟩, hsum⟩
    have := finite_of_finite I
    let _ := Fintype.ofFinite I
    let k : I → ℕ := fun i => (intEquiv N.Z (e i)).toNat
    have hek : ∀ i, e i = (k i : N.Z) := fun i => by
      apply intEquiv_injective
      rw [map_natCast, Int.toNat_of_nonneg ((intEquiv_nonneg_iff _).1 (he0 i))]
    have hk : Function.Injective k := fun i j h => he i j (by rw [hek i, hek j, h])
    let P : ℤ[X] := ∑ i, C (intEquiv N.Z (c i)) * X ^ k i
    have hcoeff : ∀ i, P.coeff (k i) = intEquiv N.Z (c i) := fun i => by
      simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [ite_eq_right_iff]; exact fun h => absurd (hk h).symm hji)
        (by simp)]
      simp
    refine ⟨P, fun h0 => hc0 ?_, ?_⟩
    · have h1 := hcoeff i0
      rw [h0, coeff_zero] at h1
      exact intEquiv_injective (h1.symm.trans (map_zero _).symm)
    · have h1 := congrArg (complexEquiv N) hsum
      rw [complexEquiv_sum, show complexEquiv N Arithmetic.zero = 0 from map_zero _] at h1
      rw [← h1]
      simp only [P, map_sum, map_mul, map_pow, aeval_X, map_intCast, eq_intCast]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = complexEquiv N (toC N (c i) * q (e i))
      rw [map_mul, complexEquiv_toC, hek i, isNatPowers_natCast hq, map_pow]
  · rintro ⟨P, hP0, hPz⟩
    have hfin : TheoryLayer.Sets.Finite {n // n ∈ P.support} := finite_of_mathlib _
    refine ⟨{n // n ∈ P.support}, hfin, fun i => (i.val : N.Z), fun i => (intEquiv N.Z).symm (P.coeff i.val),
      fun m => z ^ (intEquiv N.Z m).toNat, isNatPowers_pow z, fun i j h => Subtype.ext (Nat.cast_injective h),
      fun i => Nat.cast_nonneg (α := N.Z) i.val,
      ⟨⟨P.natDegree, natDegree_mem_support_of_nonzero hP0⟩, fun h => ?_⟩, ?_⟩
    · have h1 := congrArg (intEquiv N.Z) h
      rw [intEquiv_intEquiv_symm] at h1
      exact leadingCoeff_ne_zero.2 hP0 (h1.trans (map_zero _))
    · apply complexEquiv_injective
      rw [complexEquiv_sum, show complexEquiv N Arithmetic.zero = 0 from map_zero _, ← hPz, aeval_def,
        eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun i _ => ?_
      show complexEquiv N (toC N ((intEquiv N.Z).symm (P.coeff i.val)) * z ^ (intEquiv N.Z (i.val : N.Z)).toNat) = _
      rw [map_mul, complexEquiv_toC, intEquiv_intEquiv_symm, map_natCast, Int.toNat_natCast, map_pow,
        algebraMap_int_eq, eq_intCast]

/-- The book's algebraic numbers are those algebraic over `ℚ`. -/
theorem isAlgebraic_iff_rat (z : N.C) : IsAlgebraic N z ↔ _root_.IsAlgebraic ℚ (complexEquiv N z) := by
  rw [isAlgebraic_iff, IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ]

/-! ## Automorphisms -/

/-- An automorphism of the book maps `1` to `1`. -/
theorem isAutomorphism_map_one {σ : N.C → N.C} (h : IsAutomorphism N σ) : σ 1 = 1 := by
  obtain ⟨z, hz⟩ := h.1.2 1
  have h1 : σ (1 * z) = σ 1 * σ z := h.2.2 1 z
  rw [one_mul, hz, mul_one] at h1
  exact h1.symm

/-- An automorphism of the book as a ring isomorphism of Mathlib. -/
noncomputable def automorphismRingEquiv {σ : N.C → N.C} (h : IsAutomorphism N σ) : N.C ≃+* N.C :=
  RingEquiv.ofBijective (R := N.C) (S := N.C) (F := N.C →+* N.C)
    { toFun := σ
      map_one' := isAutomorphism_map_one h
      map_mul' := h.2.2
      map_zero' := by
        have h0 : σ (0 + 0) = σ 0 + σ 0 := h.2.1 0 0
        rw [add_zero] at h0
        exact left_eq_add.1 h0
      map_add' := h.2.1 }
    ((TheoryLayer.Proofs.Sets.bijective_iff σ).1 h.1)

/-- **Bridge: the book's automorphisms of `ℂ` are Mathlib's `ℂ ≃+* ℂ`.** -/
theorem isAutomorphism_iff (σ : N.C → N.C) :
    IsAutomorphism N σ ↔ ∃ τ : ℂ ≃+* ℂ, ∀ z, complexEquiv N (σ z) = τ (complexEquiv N z) := by
  constructor
  · intro h
    refine ⟨(complexEquiv N).symm.trans ((automorphismRingEquiv h).trans (complexEquiv N)), fun z => ?_⟩
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    rfl
  · rintro ⟨τ, hτ⟩
    have hσ : ∀ z, σ z = (complexEquiv N).symm (τ (complexEquiv N z)) := fun z => by
      rw [← hτ, RingEquiv.symm_apply_apply]
    have hbij : Function.Bijective σ := by
      have : σ = fun z => ((complexEquiv N).trans (τ.trans (complexEquiv N).symm)) z := funext fun z => hσ z
      rw [this]
      exact RingEquiv.bijective _
    refine ⟨(TheoryLayer.Proofs.Sets.bijective_iff σ).2 hbij, fun z w => ?_, fun z w => ?_⟩
    · show σ (z + w) = σ z + σ w
      rw [hσ, hσ, hσ, map_add, map_add, map_add]
    · show σ (z * w) = σ z * σ w
      rw [hσ, hσ, hσ, map_mul, map_mul, map_mul]

/-- Complex conjugation is an automorphism of the book. -/
theorem isAutomorphism_conj : IsAutomorphism N conj :=
  ⟨⟨fun z w h => by rw [← conj_conj z, h, conj_conj], fun z => ⟨conj z, conj_conj z⟩⟩, conj_add,
    TheoryLayer.Proofs.UnitaryGroup1.conj_mul⟩

/-! ## Places -/

/-- **Bridge: the book's `ℓ`-adic absolute values** are the nonarchimedean absolute values `w` on `ℂ` with
`w ℓ = 1/ℓ`, transported. -/
theorem isAdicAbsoluteValue_iff (ℓ : N.Z) (v : N.C → N.R) :
    IsAdicAbsoluteValue N ℓ v ↔ IsPrime N ℓ ∧ ∃ w : AbsoluteValue ℂ ℝ, IsNonarchimedean w ∧
      w (intEquiv N.Z ℓ : ℂ) = (intEquiv N.Z ℓ : ℝ)⁻¹ ∧ ∀ z, realEquiv N.R (v z) = w (complexEquiv N z) := by
  constructor
  · rintro ⟨hp, h0, hpos, hmul, hadd, hℓ⟩
    have h0' : v 0 = 0 := h0
    have hpos' : ∀ z, z ≠ 0 → 0 < realEquiv N.R (v z) := fun z hz => by
      rw [← map_zero (realEquiv N.R)]
      exact (map_lt_map_iff (realEquiv N.R)).2 (hpos z hz)
    have hmul' : ∀ z w, v (z * w) = v z * v w := hmul
    have hadd' : ∀ z w, v (z + w) ≤ v z ∨ v (z + w) ≤ v w := hadd
    have hℓ' : v (toC N ℓ) * N.cast ℓ = 1 := hℓ
    have hnn : ∀ z, 0 ≤ realEquiv N.R (v z) := fun z => by
      by_cases hz : z = 0
      · rw [hz, h0', map_zero]
      · exact (hpos' z hz).le
    let w : AbsoluteValue ℂ ℝ :=
      { toFun := fun x => realEquiv N.R (v ((complexEquiv N).symm x))
        map_mul' := fun x y => by simp only [map_mul, hmul']
        nonneg' := fun x => hnn _
        eq_zero' := fun x => by
          constructor
          · intro h
            by_contra hx
            have := hpos' ((complexEquiv N).symm x) (by simpa using hx)
            exact absurd h this.ne'
          · rintro rfl
            simp only [map_zero, h0']
        add_le' := fun x y => by
          simp only [map_add]
          rcases hadd' ((complexEquiv N).symm x) ((complexEquiv N).symm y) with h | h
          · exact ((map_le_map_iff (realEquiv N.R)).2 h).trans (le_add_of_nonneg_right (hnn _))
          · exact ((map_le_map_iff (realEquiv N.R)).2 h).trans (le_add_of_nonneg_left (hnn _)) }
    have hw : ∀ x, w x = realEquiv N.R (v ((complexEquiv N).symm x)) := fun _ => rfl
    refine ⟨hp, w, fun x y => ?_, ?_, fun z => by rw [hw, RingEquiv.symm_apply_apply]⟩
    · rw [hw, hw, hw, map_add]
      rcases hadd' ((complexEquiv N).symm x) ((complexEquiv N).symm y) with h | h
      · exact ((map_le_map_iff (realEquiv N.R)).2 h).trans (le_max_left _ _)
      · exact ((map_le_map_iff (realEquiv N.R)).2 h).trans (le_max_right _ _)
    · have h1 := congrArg (realEquiv N.R) hℓ'
      rw [map_mul, map_one, realEquiv_cast] at h1
      rw [hw, ← complexEquiv_toC, RingEquiv.symm_apply_apply]
      exact eq_inv_of_mul_eq_one_left h1
  · rintro ⟨hp, w, hw, hwℓ, hv⟩
    obtain ⟨q, hq, hℓq⟩ := (isPrime_iff ℓ).1 hp
    refine ⟨hp, ?_, fun z hz => ?_, fun z z' => ?_, fun z z' => ?_, ?_⟩
    · show v 0 = 0
      apply realEquiv_injective N
      rw [hv, map_zero, map_zero, map_zero]
    · show 0 < v z
      have hz' : z ≠ 0 := hz
      rw [← map_lt_map_iff (realEquiv N.R), map_zero, hv]
      exact w.pos fun h => hz' (complexEquiv_injective (h.trans (map_zero _).symm))
    · show v (z * z') = v z * v z'
      apply realEquiv_injective N
      rw [map_mul, hv, hv, hv, map_mul, map_mul]
    · show v (z + z') ≤ v z ∨ v (z + z') ≤ v z'
      rw [← map_le_map_iff (realEquiv N.R), ← map_le_map_iff (realEquiv N.R), hv, hv, hv, map_add]
      rcases le_max_iff.1 (hw (complexEquiv N z) (complexEquiv N z')) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · show v (toC N ℓ) * N.cast ℓ = 1
      apply realEquiv_injective N
      have hq0 : (intEquiv N.Z ℓ : ℝ) ≠ 0 := by rw [hℓq]; exact_mod_cast hq.ne_zero
      rw [map_mul, map_one, hv, complexEquiv_toC, hwℓ, realEquiv_cast, inv_mul_cancel₀ hq0]

end Bridges

/-! ## The claims -/

section Claims

variable (N : NumberSystem)

theorem rationalAlgebraic : TheoryLayer.AlgebraicNumbers.RationalAlgebraic N := by
  intro z hz
  obtain ⟨r, hr⟩ := (isRational_iff z).1 hz
  rw [isAlgebraic_iff_rat, hr]
  exact isAlgebraic_algebraMap (A := ℂ) r

theorem algebraicSubfield : TheoryLayer.AlgebraicNumbers.AlgebraicSubfield N := by
  refine ⟨fun z w hz hw => ⟨?_, ?_⟩, fun z hz => ⟨?_, ?_⟩, fun z w hz hzw => ?_⟩
  · show IsAlgebraic N (z + w)
    rw [isAlgebraic_iff, map_add]
    exact ((isAlgebraic_iff z).1 hz).add ((isAlgebraic_iff w).1 hw)
  · show IsAlgebraic N (z * w)
    rw [isAlgebraic_iff, map_mul]
    exact ((isAlgebraic_iff z).1 hz).mul ((isAlgebraic_iff w).1 hw)
  · show IsAlgebraic N (-z)
    rw [isAlgebraic_iff, map_neg]
    exact ((isAlgebraic_iff z).1 hz).neg
  · rw [isAlgebraic_iff, complexEquiv_conj]
    exact ((isAlgebraic_iff z).1 hz).algHom (starRingEnd ℂ).toIntAlgHom
  · have hzw' : z * w = 1 := hzw
    have h1 : complexEquiv N w = (complexEquiv N z)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← map_mul, hzw', map_one])
    rw [isAlgebraic_iff, h1]
    exact ((isAlgebraic_iff z).1 hz).inv

theorem automorphismsAlgebraic : TheoryLayer.AlgebraicNumbers.AutomorphismsAlgebraic N := by
  refine ⟨isAutomorphism_conj, fun σ z hσ hz => ?_⟩
  obtain ⟨τ, hτ⟩ := (isAutomorphism_iff σ).1 hσ
  rw [isAlgebraic_iff, hτ]
  exact ((isAlgebraic_iff z).1 hz).algHom (τ : ℂ →+* ℂ).toIntAlgHom

theorem placesExist : TheoryLayer.AlgebraicNumbers.PlacesExist N := by
  refine ⟨fun ℓ hℓ => ?_, fun ℓ v hv => ?_⟩
  · obtain ⟨q, hq, hℓq⟩ := (isPrime_iff ℓ).1 hℓ
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨w, hw, hwq⟩ := exists_padicAbsoluteValue q
    refine ⟨fun z => (realEquiv N.R).symm (w (complexEquiv N z)), (isAdicAbsoluteValue_iff ℓ _).2
      ⟨hℓ, w, hw, ?_, fun z => OrderRingIso.apply_symm_apply _ _⟩⟩
    rw [hℓq]
    exact_mod_cast hwq
  · obtain ⟨hp, h0, hpos, hmul, hadd, hℓ⟩ := hv
    have h0' : v 0 = 0 := h0
    have hpos' : ∀ z : N.C, z ≠ 0 → 0 < v z := hpos
    have hmul' : ∀ z w : N.C, v (z * w) = v z * v w := hmul
    have hadd' : ∀ z w : N.C, v (z + w) ≤ v z ∨ v (z + w) ≤ v w := hadd
    have hℓ' : v (toC N ℓ) * N.cast ℓ = 1 := hℓ
    refine ⟨hp, ?_, fun z hz => ?_, fun z w => ?_, fun z w => ?_, ?_⟩
    · show v (conj 0) = 0
      rw [conj_zero, h0']
    · have hz' : z ≠ 0 := hz
      show 0 < v (conj z)
      exact hpos' _ fun h => hz' (by rw [← conj_conj z, h, conj_zero])
    · show v (conj (z * w)) = v (conj z) * v (conj w)
      rw [TheoryLayer.Proofs.UnitaryGroup1.conj_mul]; exact hmul' _ _
    · show v (conj (z + w)) ≤ v (conj z) ∨ v (conj (z + w)) ≤ v (conj w)
      rw [conj_add]; exact hadd' _ _
    · have h1 : conj (toC N ℓ) = toC N ℓ := by
        apply complexEquiv_injective
        rw [complexEquiv_conj, complexEquiv_toC]
        simp
      show v (conj (toC N ℓ)) * N.cast ℓ = 1
      rw [h1]; exact hℓ'

theorem almostAllUnits : TheoryLayer.AlgebraicNumbers.AlmostAllUnits N := by
  intro z hz hz0
  have hz0 : z ≠ 0 := hz0
  have hz' := (isAlgebraic_iff z).1 hz
  have hz0' : complexEquiv N z ≠ 0 := fun h => hz0 (complexEquiv_injective (h.trans (map_zero _).symm))
  obtain ⟨X, hX⟩ := exists_forall_absoluteValue_eq_one hz' hz0'
  refine ⟨(X : N.Z), fun ℓ v hv hXℓ => ?_⟩
  obtain ⟨hp, w, hw, hwℓ, hvw⟩ := (isAdicAbsoluteValue_iff ℓ v).1 hv
  obtain ⟨q, hq, hℓq⟩ := (isPrime_iff ℓ).1 hp
  have hXq : X < q := by
    have h1 := (intEquiv_lt_iff _ _).1 hXℓ
    rw [map_natCast, hℓq] at h1
    exact_mod_cast h1
  have hwq : w q < 1 := by
    have h1 : w ((q : ℤ) : ℂ) = ((q : ℤ) : ℝ)⁻¹ := by rw [← hℓq]; exact hwℓ
    push_cast at h1
    rw [h1]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  show v z = 1
  apply realEquiv_injective N
  rw [hvw, map_one]
  exact hX q hq hXq w hw hwq

end Claims

/-- The claims of the book `TheoryLayer.Books.AlgebraicNumbers`, under its assumptions (the claims of the books
`Fields` and `Arithmetic`). -/
theorem claims : TheoryLayer.AlgebraicNumbers.Claims :=
  { assumeFields, TheoryLayer.Proofs.Arithmetic.claims with
    rationalAlgebraic := rationalAlgebraic
    algebraicSubfield := algebraicSubfield
    automorphismsAlgebraic := automorphismsAlgebraic
    placesExist := placesExist
    almostAllUnits := almostAllUnits }

end TheoryLayer.Proofs.AlgebraicNumbers
