import Mathlib
import TheoryLayer.Books.Arithmetic
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.Numbers
import TheoryLayer.Proofs.Sets
import TheoryLayer.Proofs.Fields
import TheoryLayer.Proofs.ExpLog

/-!
# Proofs for the book `TheoryLayer.Books.Arithmetic`

Untrusted proof code. Everything is transported to Mathlib along the isomorphisms `intEquiv N.Z : N.Z ≃+*o ℤ` and
`realEquiv N.R : N.R ≃+*o ℝ`.

**Bridges** (the book's notions are Mathlib's):

* `realEquiv_cast`: `realEquiv N.R (N.cast n) = intEquiv N.Z n`;
* `divides_iff`: `Divides N m n ↔ intEquiv N.Z m ∣ intEquiv N.Z n`;
* `congruent_iff`: `Congruent N M a b ↔ intEquiv N.Z a ≡ intEquiv N.Z b [ZMOD intEquiv N.Z M]`;
* `coprime_iff`: `Coprime N a b ↔ IsCoprime (intEquiv N.Z a) (intEquiv N.Z b)`;
* `isPrime_iff`: `IsPrime N p ↔ ∃ q : ℕ, q.Prime ∧ intEquiv N.Z p = q`, and `isPrime_natCast_iff`;
* `isPowerOf_iff`: `IsPowerOf N n p ↔ ∃ k : ℕ, 0 < k ∧ intEquiv N.Z n = intEquiv N.Z p ^ k`;
* `legendre_eq_legendreSym`, `legendre_eq_jacobiSym`: the book's Legendre symbol modulo a prime `d` is Mathlib's
  `legendreSym` and `jacobiSym` (Mathlib's `legendreSym 2 a` is `1` for odd `a`, as the book's);
* `vonMangoldt_eq`: `realEquiv N.R (vonMangoldt N n) = ArithmeticFunction.vonMangoldt (intEquiv N.Z n).toNat`;
* `totient_eq`: `intEquiv N.Z (totient N M hM) = Nat.totient (intEquiv N.Z M).toNat`.

The claims of the book follow.
-/

noncomputable section

namespace TheoryLayer.Proofs.Arithmetic

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval HasSize IsFinite)
open TheoryLayer.Logic (the)
open TheoryLayer.Proofs.Logic (the_spec eq_the)
open TheoryLayer.Arithmetic (Divides Congruent Coprime IsPrime IsIntPowers IsPowerOf IsLegendreSymbol IsVonMangoldt
  IsTotient)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.ExpLog (exp_eq exp_injective realEquiv_injective)

section Bridges

variable {N : NumberSystem}

/-! ## Transport along `intEquiv` -/

theorem intEquiv_injective : Function.Injective (intEquiv N.Z) := EquivLike.injective _

theorem intEquiv_symm_intEquiv (a : N.Z) : (intEquiv N.Z).symm (intEquiv N.Z a) = a :=
  OrderRingIso.symm_apply_apply _ _

theorem intEquiv_intEquiv_symm (k : ℤ) : intEquiv N.Z ((intEquiv N.Z).symm k) = k :=
  OrderRingIso.apply_symm_apply _ _

theorem intEquiv_le_iff (a b : N.Z) : a ≤ b ↔ intEquiv N.Z a ≤ intEquiv N.Z b := (map_le_map_iff _).symm

theorem intEquiv_lt_iff (a b : N.Z) : a < b ↔ intEquiv N.Z a < intEquiv N.Z b := (map_lt_map_iff _).symm

theorem intEquiv_pos_iff (a : N.Z) : 0 < a ↔ 0 < intEquiv N.Z a := by
  rw [intEquiv_lt_iff, map_zero]

theorem intEquiv_nonneg_iff (a : N.Z) : 0 ≤ a ↔ 0 ≤ intEquiv N.Z a := by
  rw [intEquiv_le_iff, map_zero]

/-- **Bridge: the inclusion of a number system** is the cast `ℤ → ℝ`, transported. -/
theorem realEquiv_cast (n : N.Z) : realEquiv N.R (N.cast n) = (intEquiv N.Z n : ℝ) := by
  conv_lhs => rw [← intEquiv_symm_intEquiv n, intEquiv_symm_apply, cast_intCast]
  exact map_intCast _ _

/-! ## Divisibility, congruences, coprimality -/

/-- **Bridge: divisibility** is divisibility in `ℤ`. -/
theorem divides_iff (m n : N.Z) : Divides N m n ↔ intEquiv N.Z m ∣ intEquiv N.Z n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨intEquiv N.Z k, by rw [show n = m * k from hk, map_mul]⟩
  · rintro ⟨c, hc⟩
    refine ⟨(intEquiv N.Z).symm c, ?_⟩
    show n = m * (intEquiv N.Z).symm c
    apply intEquiv_injective
    rw [map_mul, intEquiv_intEquiv_symm, hc]

/-- **Bridge: congruences** are Mathlib's `Int.ModEq`. -/
theorem congruent_iff (M a b : N.Z) :
    Congruent N M a b ↔ intEquiv N.Z a ≡ intEquiv N.Z b [ZMOD intEquiv N.Z M] := by
  show Divides N M (a + -b) ↔ _
  rw [divides_iff, map_add, map_neg, ← sub_eq_add_neg, Int.modEq_iff_dvd, dvd_sub_comm]

/-- **Bridge: coprimality** is Mathlib's `IsCoprime` in `ℤ`. -/
theorem coprime_iff (a b : N.Z) : Coprime N a b ↔ IsCoprime (intEquiv N.Z a) (intEquiv N.Z b) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  constructor
  · intro h
    have hg := h ((intEquiv N.Z).symm (Int.gcd (intEquiv N.Z a) (intEquiv N.Z b)))
      ((divides_iff _ _).2 (by rw [intEquiv_intEquiv_symm]; exact Int.gcd_dvd_left ..))
      ((divides_iff _ _).2 (by rw [intEquiv_intEquiv_symm]; exact Int.gcd_dvd_right ..))
    have hg' : (intEquiv N.Z).symm (Int.gcd (intEquiv N.Z a) (intEquiv N.Z b)) = 1 ∨
        (intEquiv N.Z).symm (Int.gcd (intEquiv N.Z a) (intEquiv N.Z b)) = -1 := hg
    rcases hg' with hg | hg
    · have := congrArg (intEquiv N.Z) hg
      rw [intEquiv_intEquiv_symm, map_one] at this
      exact_mod_cast this
    · have := congrArg (intEquiv N.Z) hg
      rw [intEquiv_intEquiv_symm, map_neg, map_one] at this
      omega
  · intro h e hea heb
    rw [divides_iff] at hea heb
    have hd : intEquiv N.Z e ∣ (Int.gcd (intEquiv N.Z a) (intEquiv N.Z b) : ℤ) := Int.dvd_coe_gcd hea heb
    rw [h, Nat.cast_one] at hd
    show e = 1 ∨ e = -1
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hd) with h1 | h1
    · left; apply intEquiv_injective; rw [h1, map_one]
    · right; apply intEquiv_injective; rw [h1, map_neg, map_one]

/-- Coprimality of non-negative integers is `Nat.Coprime` of their natural numbers. -/
theorem isCoprime_iff_coprime_toNat {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsCoprime a b ↔ Nat.Coprime a.toNat b.toNat := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast, Int.toNat_natCast, Int.toNat_natCast]

/-! ## Primes and prime powers -/

/-- **Bridge: the book's primes** are the natural prime numbers. -/
theorem isPrime_iff (p : N.Z) : IsPrime N p ↔ ∃ q : ℕ, q.Prime ∧ intEquiv N.Z p = q := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 1 < intEquiv N.Z p := by
      have := (intEquiv_lt_iff 1 p).1 h1
      rwa [map_one] at this
    refine ⟨(intEquiv N.Z p).toNat, Nat.prime_def.2 ⟨by omega, fun m hm => ?_⟩, by omega⟩
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
    have hdiv : Divides N ((intEquiv N.Z).symm m) p := by
      rw [divides_iff, intEquiv_intEquiv_symm]
      have : ((m : ℤ) ∣ ((intEquiv N.Z p).toNat : ℤ)) := Int.natCast_dvd_natCast.2 hm
      rwa [Int.toNat_of_nonneg (by omega)] at this
    have hpos : 0 < (intEquiv N.Z).symm m := by
      rw [intEquiv_pos_iff, intEquiv_intEquiv_symm]; exact_mod_cast hm0
    have h3 : (intEquiv N.Z).symm m = 1 ∨ (intEquiv N.Z).symm m = p := h2 _ hpos hdiv
    rcases h3 with h3 | h3
    · left
      have := congrArg (intEquiv N.Z) h3
      rw [intEquiv_intEquiv_symm, map_one] at this
      exact_mod_cast this
    · right
      have := congrArg (intEquiv N.Z) h3
      rw [intEquiv_intEquiv_symm] at this
      omega
  · rintro ⟨q, hq, hpq⟩
    refine ⟨?_, fun e he hdiv => ?_⟩
    · show 1 < p
      rw [intEquiv_lt_iff, map_one, hpq]
      exact_mod_cast hq.one_lt
    · have he' : 0 < intEquiv N.Z e := (intEquiv_pos_iff e).1 he
      rw [divides_iff, hpq] at hdiv
      have hdiv' : (intEquiv N.Z e).toNat ∣ q := by
        have := Int.toNat_of_nonneg he'.le
        rw [← this] at hdiv
        exact Int.natCast_dvd_natCast.1 hdiv
      show e = 1 ∨ e = p
      rcases (Nat.prime_def.1 hq).2 _ hdiv' with h | h
      · left; apply intEquiv_injective; rw [map_one]; omega
      · right; apply intEquiv_injective; rw [hpq]; omega

/-- A natural number is a prime of the book if and only if it is a prime. -/
theorem isPrime_natCast_iff (q : ℕ) : IsPrime N (q : N.Z) ↔ q.Prime := by
  rw [isPrime_iff, map_natCast]
  exact ⟨fun ⟨q', hq', h⟩ => by rw [Nat.cast_inj.1 h]; exact hq', fun h => ⟨q, h, rfl⟩⟩

/-- The values of `q` with `IsIntPowers N p q` at the natural numbers are the powers of `p`. -/
theorem isIntPowers_natCast {p : N.Z} {q : N.Z → N.Z} (h : IsIntPowers N p q) (k : ℕ) : q k = p ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, pow_zero]; exact h.1
  | succ k ih => rw [Nat.cast_succ, pow_succ, ← ih]; exact h.2 k (Nat.cast_nonneg (α := N.Z) k)

/-- `n` is a power `pᵏ`, `k ≥ 1`, in the book's sense if and only if it is one in Mathlib's sense. -/
theorem isPowerOf_iff' (n p : N.Z) : IsPowerOf N n p ↔ ∃ k : ℕ, 0 < k ∧ n = p ^ k := by
  constructor
  · rintro ⟨q, hq, k, hk0, hk⟩
    have hk0' : (0 : N.Z) < k := hk0
    obtain ⟨j, rfl⟩ := exists_natCast_of_nonneg k hk0'.le
    exact ⟨j, by exact_mod_cast hk0', by rw [← hk, isIntPowers_natCast hq]⟩
  · rintro ⟨k, hk0, rfl⟩
    refine ⟨fun m => p ^ (intEquiv N.Z m).toNat, ⟨?_, fun m hm => ?_⟩, k, ?_, ?_⟩
    · show p ^ (intEquiv N.Z 0).toNat = 1
      rw [map_zero, Int.toNat_zero, pow_zero]
    · show p ^ (intEquiv N.Z (m + 1)).toNat = p ^ (intEquiv N.Z m).toNat * p
      have hm' : 0 ≤ intEquiv N.Z m := (intEquiv_nonneg_iff m).1 hm
      rw [map_add, map_one, show (intEquiv N.Z m + 1).toNat = (intEquiv N.Z m).toNat + 1 by omega, pow_succ]
    · show (0 : N.Z) < k
      exact_mod_cast hk0
    · show p ^ (intEquiv N.Z k).toNat = p ^ k
      rw [map_natCast, Int.toNat_natCast]

/-- **Bridge: prime powers.** `n` is a power `pᵏ`, `k ≥ 1`, of `p` if and only if this holds in `ℤ`. -/
theorem isPowerOf_iff (n p : N.Z) :
    IsPowerOf N n p ↔ ∃ k : ℕ, 0 < k ∧ intEquiv N.Z n = intEquiv N.Z p ^ k := by
  rw [isPowerOf_iff']
  refine exists_congr fun k => and_congr Iff.rfl ⟨fun h => by rw [h, map_pow], fun h => ?_⟩
  apply intEquiv_injective
  rw [h, map_pow]

end Bridges

/-! ## Intervals are finite -/

theorem intervalFinite : TheoryLayer.Arithmetic.IntervalFinite := by
  intro N m n
  refine (TheoryLayer.Proofs.Sets.isFinite_iff_finite _).2 ?_
  have : _root_.Finite (Set.Icc (intEquiv N.Z m) (intEquiv N.Z n)) := Set.finite_Icc _ _
  refine Finite.of_injective (fun e : Elem (Interval N m n) =>
    (⟨intEquiv N.Z e.val, (intEquiv_le_iff _ _).1 e.mem.1, (intEquiv_le_iff _ _).1 e.mem.2⟩ :
      Set.Icc (intEquiv N.Z m) (intEquiv N.Z n))) ?_
  intro e e' h
  have h' : intEquiv N.Z e.val = intEquiv N.Z e'.val := congrArg Subtype.val h
  exact TheoryLayer.Proofs.Fields.Elem.ext' (intEquiv_injective h')

/-- The first claims of the book `TheoryLayer.Books.Arithmetic`. -/
theorem claims1 : TheoryLayer.Arithmetic.Claims1 := ⟨intervalFinite⟩

/-! ## The Legendre symbol -/

section Legendre

variable {N : NumberSystem}

/-- The Legendre symbol of a book prime `d`, from Mathlib's `jacobiSym`. -/
noncomputable def jacobiLegendre (d : N.Z) (n : N.Z) : N.Z :=
  (intEquiv N.Z).symm (jacobiSym (intEquiv N.Z n) (intEquiv N.Z d).toNat)

/-- The Legendre symbol is determined by its properties. -/
theorem isLegendreSymbol_unique {d : N.Z} {χ χ' : N.Z → N.Z} (h : IsLegendreSymbol N d χ)
    (h' : IsLegendreSymbol N d χ') : χ = χ' := by
  funext n
  by_cases h1 : Divides N d n
  · rw [(h.2 n).1 h1, (h'.2 n).1 h1]
  · by_cases h2 : ∃ a, Congruent N d n (a * a)
    · rw [(h.2 n).2.1 h1 h2, (h'.2 n).2.1 h1 h2]
    · rw [(h.2 n).2.2 h1 h2, (h'.2 n).2.2 h1 h2]

/-- Mathlib's `jacobiSym (n : ℤ) d`, for a book prime `d`, is the book's Legendre symbol. -/
theorem isLegendreSymbol_jacobiLegendre (d : N.Z) (hd : IsPrime N d) :
    IsLegendreSymbol N d (jacobiLegendre d) := by
  obtain ⟨q, hq, hdq⟩ := (isPrime_iff d).1 hd
  have : Fact q.Prime := ⟨hq⟩
  have hj : ∀ n, jacobiLegendre d n = (intEquiv N.Z).symm (legendreSym q (intEquiv N.Z n)) := fun n => by
    rw [jacobiLegendre, hdq, Int.toNat_natCast, jacobiSym.legendreSym.to_jacobiSym]
  refine ⟨hd, fun n => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · show jacobiLegendre d n = 0
    rw [divides_iff, hdq] at h1
    rw [hj, (legendreSym.eq_zero_iff q _).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h1), map_zero]
  · show jacobiLegendre d n = 1
    rw [divides_iff, hdq] at h1
    have h0 : ((intEquiv N.Z n : ℤ) : ZMod q) ≠ 0 := fun h => h1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    obtain ⟨a, ha⟩ := h2
    have ha' : Congruent N d n (a * a) := ha
    rw [congruent_iff, hdq, map_mul, Int.ModEq, ← ZMod.intCast_eq_intCast_iff'] at ha'
    have ha := ha'
    rw [hj, (legendreSym.eq_one_iff q h0).2 ⟨(intEquiv N.Z a : ZMod q), by rw [ha]; push_cast; rfl⟩, map_one]
  · show jacobiLegendre d n = -1
    rw [divides_iff, hdq] at h1
    rw [hj, (legendreSym.eq_neg_one_iff q).2 ?_, map_neg, map_one]
    rintro ⟨r, hr⟩
    apply h2
    refine ⟨(intEquiv N.Z).symm (r.val : ℤ), ?_⟩
    show Congruent N d n ((intEquiv N.Z).symm (r.val : ℤ) * (intEquiv N.Z).symm (r.val : ℤ))
    rw [congruent_iff, hdq, map_mul, intEquiv_intEquiv_symm, Int.ModEq, ← ZMod.intCast_eq_intCast_iff', hr]
    push_cast
    rw [ZMod.natCast_zmod_val]

theorem legendreExistsUnique (N : NumberSystem) : TheoryLayer.Arithmetic.LegendreExistsUnique N :=
  fun d hd => ⟨jacobiLegendre d, isLegendreSymbol_jacobiLegendre d hd,
    fun _ h => isLegendreSymbol_unique h (isLegendreSymbol_jacobiLegendre d hd)⟩

end Legendre

/-! ## The von Mangoldt function -/

section VonMangoldt

variable [TheoryLayer.ExpLog.Claims1] (N : NumberSystem)

/-- The von Mangoldt function of the book, from Mathlib's `ArithmeticFunction.vonMangoldt`. -/
noncomputable def realVonMangoldt (n : N.Z) : N.R :=
  (realEquiv N.R).symm (ArithmeticFunction.vonMangoldt (intEquiv N.Z n).toNat)

theorem isVonMangoldt_realVonMangoldt : IsVonMangoldt N (realVonMangoldt N) := by
  refine ⟨fun n p hp hn => ?_, fun n hn h => ?_, fun n hn => ?_⟩
  · obtain ⟨q, hq, hpq⟩ := (isPrime_iff p).1 hp
    obtain ⟨k, hk, hnk⟩ := (isPowerOf_iff n p).1 hn
    apply realEquiv_injective N
    rw [exp_eq, realEquiv_cast, realVonMangoldt, OrderRingIso.apply_symm_apply, hnk, hpq,
      show ((q : ℤ) ^ k).toNat = q ^ k by rw [← Nat.cast_pow, Int.toNat_natCast],
      ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hq,
      Real.exp_log (by exact_mod_cast hq.pos), Int.cast_natCast]
  · show (realEquiv N.R).symm (ArithmeticFunction.vonMangoldt (intEquiv N.Z n).toNat) = 0
    have hn' : 0 < intEquiv N.Z n := (intEquiv_pos_iff n).1 hn
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2, map_zero]
    intro hpp
    obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff _).1 hpp
    apply h
    refine ⟨(intEquiv N.Z).symm q, (isPrime_iff _).2 ⟨q, hq, intEquiv_intEquiv_symm _⟩,
      (isPowerOf_iff _ _).2 ⟨k, hk, ?_⟩⟩
    rw [intEquiv_intEquiv_symm, ← Int.toNat_of_nonneg hn'.le, ← hqk]
    push_cast
    rfl
  · show (realEquiv N.R).symm (ArithmeticFunction.vonMangoldt (intEquiv N.Z n).toNat) = 0
    have hn' : intEquiv N.Z n ≤ 0 := by
      have := (intEquiv_le_iff n 0).1 hn
      rwa [map_zero] at this
    rw [Int.toNat_of_nonpos hn', ArithmeticFunction.map_zero, map_zero]

/-- The von Mangoldt function is determined by its properties. -/
theorem isVonMangoldt_unique {Λ Λ' : N.Z → N.R} (h : IsVonMangoldt N Λ) (h' : IsVonMangoldt N Λ') : Λ = Λ' := by
  funext n
  by_cases hn : (0 : N.Z) < n
  · by_cases hp : ∃ p, IsPrime N p ∧ IsPowerOf N n p
    · obtain ⟨p, hp, hnp⟩ := hp
      exact exp_injective N ((h.1 n p hp hnp).trans (h'.1 n p hp hnp).symm)
    · rw [h.2.1 n hn hp, h'.2.1 n hn hp]
  · have hn' : n ≤ 0 := le_of_not_gt hn
    rw [h.2.2 n hn', h'.2.2 n hn']

theorem vonMangoldtExistsUnique : TheoryLayer.Arithmetic.VonMangoldtExistsUnique N :=
  ⟨realVonMangoldt N, isVonMangoldt_realVonMangoldt N,
    fun _ h => isVonMangoldt_unique N h (isVonMangoldt_realVonMangoldt N)⟩

end VonMangoldt

/-! ## The totient -/

section Totient

variable {N : NumberSystem}

/-- The integers `1 ≤ n ≤ M` coprime to `M`, as a subset of the book's integers. -/
def totientSet (M : N.Z) : Subset N.Z := fun n => Interval N 1 M n ∧ Coprime N n M

/-- For `M ≥ 1`, the integers `1 ≤ n ≤ M` coprime to `M` are the natural numbers counted by `Nat.totient`. -/
noncomputable def totientEquiv (M : N.Z) (hM : 0 < M) :
    Elem (totientSet M) ≃
      {x : ℕ // x ∈ ((Finset.Ico 1 (1 + (intEquiv N.Z M).toNat)).filter ((intEquiv N.Z M).toNat.Coprime ·))} :=
  have hM' : 0 < intEquiv N.Z M := (intEquiv_pos_iff M).1 hM
  have hmem : ∀ n : N.Z, totientSet M n ↔ 1 ≤ intEquiv N.Z n ∧ intEquiv N.Z n ≤ intEquiv N.Z M ∧
      IsCoprime (intEquiv N.Z n) (intEquiv N.Z M) := fun n => by
    show (1 ≤ n ∧ n ≤ M) ∧ Coprime N n M ↔ _
    rw [intEquiv_le_iff 1, intEquiv_le_iff n, map_one, coprime_iff, and_assoc]
  { toFun := fun e => ⟨(intEquiv N.Z e.val).toNat, by
      obtain ⟨h1, h2, h3⟩ := (hmem e.val).1 e.mem
      rw [Finset.mem_filter, Finset.mem_Ico, Nat.coprime_comm, ← isCoprime_iff_coprime_toNat (by omega) hM'.le]
      exact ⟨⟨by omega, by omega⟩, h3⟩⟩
    invFun := fun x => ⟨(intEquiv N.Z).symm x.val, by
      have hx := Finset.mem_filter.1 x.2
      have hx1 := Finset.mem_Ico.1 hx.1
      have h3 := hx.2
      rw [hmem, intEquiv_intEquiv_symm]
      refine ⟨by omega, by omega, ?_⟩
      rw [isCoprime_iff_coprime_toNat (by omega) hM'.le, Int.toNat_natCast, Nat.coprime_comm]
      exact h3⟩
    left_inv := fun e => TheoryLayer.Proofs.Fields.Elem.ext' (by
      obtain ⟨h1, -, -⟩ := (hmem e.val).1 e.mem
      show (intEquiv N.Z).symm ((intEquiv N.Z e.val).toNat : ℤ) = e.val
      rw [Int.toNat_of_nonneg (by omega), intEquiv_symm_intEquiv])
    right_inv := fun x => Subtype.ext (by
      show (intEquiv N.Z ((intEquiv N.Z).symm (x.val : ℤ))).toNat = x.val
      rw [intEquiv_intEquiv_symm, Int.toNat_natCast]) }

theorem totientSet_finite (M : N.Z) (hM : 0 < M) : _root_.Finite (Elem (totientSet M)) :=
  Finite.of_equiv _ (totientEquiv M hM).symm

/-- The number of integers `1 ≤ n ≤ M` coprime to `M` is `Nat.totient`. -/
theorem card_totientSet (M : N.Z) (hM : 0 < M) :
    Nat.card (Elem (totientSet M)) = Nat.totient (intEquiv N.Z M).toNat := by
  rw [Nat.card_congr (totientEquiv M hM), Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.filter_coprime_Ico_eq_totient]

/-- `IsTotient N M t` says that `t` is the number of elements of `totientSet M`. -/
theorem isTotient_iff (M : N.Z) (hM : 0 < M) (t : N.Z) :
    IsTotient N M t ↔ intEquiv N.Z t = Nat.totient (intEquiv N.Z M).toNat := by
  have := totientSet_finite M hM
  show HasSize N (Elem (totientSet M)) t ↔ _
  rw [TheoryLayer.Proofs.Sets.hasSize_iff_card, card_totientSet M hM]
  refine ⟨fun h => by rw [h.2, map_natCast], fun h => ⟨inferInstance, ?_⟩⟩
  apply intEquiv_injective
  rw [h, map_natCast]

theorem totientExistsUnique (N : NumberSystem) : TheoryLayer.Arithmetic.TotientExistsUnique N := by
  intro M hM
  refine ⟨(Nat.totient (intEquiv N.Z M).toNat : N.Z), (isTotient_iff M hM _).2 (map_natCast _ _),
    fun t ht => intEquiv_injective ?_⟩
  rw [(isTotient_iff M hM t).1 ht, map_natCast]

end Totient

/-! ## The claims -/

/-- The claims of the book `TheoryLayer.Books.Arithmetic`. -/
theorem claims : TheoryLayer.Arithmetic.Claims :=
  { claims1, TheoryLayer.Proofs.Sets.claims, TheoryLayer.Proofs.ExpLog.claims with
    legendreExistsUnique := legendreExistsUnique
    vonMangoldtExistsUnique := @vonMangoldtExistsUnique TheoryLayer.Proofs.ExpLog.claims1
    totientExistsUnique := totientExistsUnique }

/-! ## Bridges for the book's functions -/

section FunctionBridges

variable [c : TheoryLayer.Arithmetic.Claims] {N : NumberSystem}

/-- The book's Legendre symbol is `jacobiLegendre`. -/
theorem legendre_eq_jacobiLegendre (d : N.Z) (hd : IsPrime N d) :
    TheoryLayer.Arithmetic.legendre N d hd = jacobiLegendre d :=
  (eq_the (c.legendreExistsUnique N d hd) _ (isLegendreSymbol_jacobiLegendre d hd)).symm

/-- **Bridge: the book's Legendre symbol** modulo a prime `d` is Mathlib's Jacobi symbol `J(n | d)`. -/
theorem legendre_eq_jacobiSym (d : N.Z) (hd : IsPrime N d) (n : N.Z) :
    intEquiv N.Z (TheoryLayer.Arithmetic.legendre N d hd n) =
      jacobiSym (intEquiv N.Z n) (intEquiv N.Z d).toNat := by
  rw [legendre_eq_jacobiLegendre]
  exact intEquiv_intEquiv_symm _

/-- **Bridge: the book's Legendre symbol** modulo a prime `d = q` is Mathlib's `legendreSym q`. -/
theorem legendre_eq_legendreSym (d : N.Z) (hd : IsPrime N d) (q : ℕ) [Fact q.Prime] (hq : intEquiv N.Z d = q)
    (n : N.Z) : intEquiv N.Z (TheoryLayer.Arithmetic.legendre N d hd n) = legendreSym q (intEquiv N.Z n) := by
  rw [legendre_eq_jacobiSym, hq, Int.toNat_natCast, jacobiSym.legendreSym.to_jacobiSym]

/-- The book's von Mangoldt function is `realVonMangoldt`. -/
theorem vonMangoldt_eq_realVonMangoldt : TheoryLayer.Arithmetic.vonMangoldt N = realVonMangoldt N :=
  (eq_the (c.vonMangoldtExistsUnique N) _ (isVonMangoldt_realVonMangoldt N)).symm

/-- **Bridge: the book's von Mangoldt function** is Mathlib's `ArithmeticFunction.vonMangoldt`. -/
theorem vonMangoldt_eq (n : N.Z) :
    realEquiv N.R (TheoryLayer.Arithmetic.vonMangoldt N n) =
      ArithmeticFunction.vonMangoldt (intEquiv N.Z n).toNat := by
  rw [vonMangoldt_eq_realVonMangoldt]
  exact OrderRingIso.apply_symm_apply _ _

/-- **Bridge: the book's totient** is Mathlib's `Nat.totient`. -/
theorem totient_eq (M : N.Z) (hM : 0 < M) :
    intEquiv N.Z (TheoryLayer.Arithmetic.totient N M hM) = Nat.totient (intEquiv N.Z M).toNat :=
  (isTotient_iff M hM _).1 (the_spec (c.totientExistsUnique N M hM))

end FunctionBridges

end TheoryLayer.Proofs.Arithmetic
