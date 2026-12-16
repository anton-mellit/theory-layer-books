import Mathlib

/-!
# The crossing identity for the transposed powers of the generator matrix of `gl_p`

Untrusted proof code. Pure algebra, no dependence on the rest of the project.

Let `R` be a ring, not necessarily commutative, and `E : n → n → R` a *gl-family* (`IsGlFamily`):
`[E_ab, E_cd] = δ_bc E_ad − δ_da E_cb`. Put `𝔸 = (E_ij)`, a matrix with entries in `R` (`Matrix.of E`), and
`p = |n|`. Since `R` is not commutative, `(X Y)ᵀ ≠ Yᵀ Xᵀ` in general. The results:

* A matrix `X` over `R` is *covariant* (`IsCovariant E X`) if `[E_ab, X_cd] = δ_bc X_ad − δ_da X_cb`. The identity
  matrix is covariant; sums, products and central multiples of covariant matrices are covariant, because
  `[E_ab, (XY)_cd] = Σ_k [E_ab, X_ck] Y_kd + X_ck [E_ab, Y_kd]`. Hence all powers of `𝔸` and all polynomials in `𝔸`
  with complex coefficients are covariant (`comm_pow`, `isCovariant_aeval`).
* The trace of a covariant matrix commutes with every `E_ab` (`IsCovariant.commute_trace`,
  `commute_trace_pow`, `commute_trace_aeval`): `Σ_c [E_ab, X_cc] = X_ab − X_ab = 0`.
* **Crossing** (`IsCovariant.transpose_mul_of`): for a covariant `X`,
  `(X 𝔸)ᵀ = (𝔸ᵀ + p) Xᵀ − tr X`. Indeed `(𝔸ᵀ Xᵀ)_ij = Σ_k E_ki X_jk` and `((X 𝔸)ᵀ)_ij = Σ_k X_jk E_ki`; the
  difference is `Σ_k [E_ki, X_jk] = δ_ij tr X − p X_ji`. This step uses only the covariance of `X`.
  Special cases: `transpose_pow_succ` (`X = 𝔸^m`) and `transpose_mul_aeval` (`X = φ(𝔸)`, `φ ∈ ℂ[X]`).
* **Divided differences** (`divDiff`, `divDiff_spec`, `divDiff_crossing`): for `c ∈ ℂ[X]` and `v ∈ ℂ` let `q` be the
  polynomial with `(v − X) q = c(v) − c`, and `G = q(𝔸)`. Then `𝔸 G = v G − c(v) + c(𝔸)`, and crossing gives
  `(v − p) Gᵀ − 𝔸ᵀ Gᵀ = c(v) − c(𝔸)ᵀ − tr G`.
* **The dual family** (`IsGlFamily.dual`): `E'_ab = −E_ba` is again a gl-family, with matrix `−𝔸ᵀ`. Crossing for it
  reads (`transpose_mul_aeval_transpose`): `(𝔸ᵀ ψ(𝔸ᵀ))ᵀ = (𝔸 − p) ψ(𝔸ᵀ)ᵀ + tr ψ(𝔸ᵀ)` for `ψ ∈ ℂ[X]`, and
  `tr ψ(𝔸ᵀ)` commutes with every `E_ab` (`commute_trace_aeval_transpose`).

In resolvent form the crossing identity says `(u − 𝔸ᵀ)⁻¹ = ζ(u) ((u + p − 𝔸)⁻¹)ᵀ` with a central `ζ(u)`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Crossing

open Matrix Polynomial

variable {n : Type*} [DecidableEq n] {R : Type*} [Ring R]

/-- A *gl-family* in a ring `R`: elements `E a b` with `[E_ab, E_cd] = δ_bc E_ad − δ_da E_cb`. -/
def IsGlFamily (E : n → n → R) : Prop :=
  ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)

/-- A matrix `X` over `R` is *covariant* for the family `E` if its entries satisfy
`[E_ab, X_cd] = δ_bc X_ad − δ_da X_cb`, the commutation relations of the entries of `𝔸 = (E_ij)` itself. -/
def IsCovariant (E : n → n → R) (X : Matrix n n R) : Prop :=
  ∀ a b c d, E a b * X c d - X c d * E a b = (if b = c then X a d else 0) - (if d = a then X c b else 0)

/-- The matrix `𝔸 = (E_ij)` of a gl-family is covariant: this is the definition of a gl-family. -/
theorem isCovariant_of {E : n → n → R} (hE : IsGlFamily E) : IsCovariant E (of E) := hE

namespace IsCovariant

variable {E : n → n → R} {X Y : Matrix n n R}

theorem one : IsCovariant E (1 : Matrix n n R) := by
  intro a b c d
  have h : E a b * (1 : Matrix n n R) c d - (1 : Matrix n n R) c d * E a b = 0 := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  rw [h]
  by_cases h1 : b = c <;> by_cases h2 : d = a
  · subst h1 h2
    simp
  · simp [h1, h2, Matrix.one_apply_ne (Ne.symm h2)]
  · simp [h1, h2, Matrix.one_apply_ne (Ne.symm h1)]
  · simp [h1, h2]

theorem zero : IsCovariant E (0 : Matrix n n R) := by
  intro a b c d
  simp

theorem add (hX : IsCovariant E X) (hY : IsCovariant E Y) : IsCovariant E (X + Y) := by
  intro a b c d
  have h1 := hX a b c d
  have h2 := hY a b c d
  simp only [Matrix.add_apply, mul_add, add_mul]
  rw [add_sub_add_comm, h1, h2]
  split_ifs <;> abel

theorem neg (hX : IsCovariant E X) : IsCovariant E (-X) := by
  intro a b c d
  have h1 := hX a b c d
  simp only [Matrix.neg_apply, mul_neg, neg_mul]
  rw [← neg_sub', h1]
  split_ifs <;> abel

/-- Multiples by central scalars: here scalars from a commutative ring `S` over which `R` is an algebra. -/
theorem smul {S : Type*} [CommSemiring S] [Algebra S R] (hX : IsCovariant E X) (z : S) :
    IsCovariant E (z • X) := by
  intro a b c d
  have h1 := hX a b c d
  simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc]
  rw [← smul_sub, h1]
  split_ifs <;> simp [smul_sub]

variable [Fintype n]

/-- `[E_ab, (XY)_cd] = Σ_k ([E_ab, X_ck] Y_kd + X_ck [E_ab, Y_kd])`, and the two middle terms cancel. -/
theorem mul (hX : IsCovariant E X) (hY : IsCovariant E Y) : IsCovariant E (X * Y) := by
  intro a b c d
  have key : ∀ k, E a b * (X c k * Y k d) - X c k * Y k d * E a b =
      (E a b * X c k - X c k * E a b) * Y k d + X c k * (E a b * Y k d - Y k d * E a b) := by
    intro k
    noncomm_ring
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  simp only [key, hX a b c, hY a b, sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> (try simp only [Finset.sum_const_zero]) <;> abel

theorem pow (hX : IsCovariant E X) (m : ℕ) : IsCovariant E (X ^ m) := by
  induction m with
  | zero => simpa using one
  | succ m ih => simpa [pow_succ] using ih.mul hX

/-- Polynomials with complex coefficients in a covariant matrix are covariant. -/
theorem aeval [Algebra ℂ R] (hX : IsCovariant E X) (φ : ℂ[X]) : IsCovariant E (aeval X φ) := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial m z =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact (hX.pow m).smul z

/-- The trace of a covariant matrix commutes with every `E_ab`: `Σ_c [E_ab, X_cc] = X_ab − X_ab = 0`. -/
theorem commute_trace (hX : IsCovariant E X) (a b : n) : Commute (E a b) (trace X) := by
  rw [commute_iff_eq, ← sub_eq_zero]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  simp [hX a b, Finset.sum_sub_distrib]

/-- **Crossing.** For a covariant matrix `X`: `(X 𝔸)ᵀ = (𝔸ᵀ + p) Xᵀ − tr X`, where `p = |n|`. Entrywise,
`(𝔸ᵀ Xᵀ)_ij − ((X 𝔸)ᵀ)_ij = Σ_k [E_ki, X_jk] = δ_ij tr X − p X_ji`. -/
theorem transpose_mul_of (hX : IsCovariant E X) :
    (X * of E)ᵀ = ((of E)ᵀ + (Fintype.card n : R) • (1 : Matrix n n R)) * Xᵀ - scalar n (trace X) := by
  ext i j
  have h : ∑ k, (E k i * X j k - X j k * E k i) = (if i = j then trace X else 0) - (Fintype.card n : R) * X j i := by
    simp only [hX _ i j _, ite_true, Finset.sum_sub_distrib]
    simp [Matrix.trace]
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at h
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  rw [h]
  abel

end IsCovariant

section Powers

variable [Fintype n] {E : n → n → R}

/-- The powers of `𝔸` are covariant: `[E_ab, (𝔸^m)_cd] = δ_bc (𝔸^m)_ad − δ_da (𝔸^m)_cb`. -/
theorem comm_pow (hE : IsGlFamily E) (m : ℕ) (a b c d : n) :
    E a b * (of E ^ m) c d - (of E ^ m) c d * E a b =
      (if b = c then (of E ^ m) a d else 0) - (if d = a then (of E ^ m) c b else 0) :=
  (isCovariant_of hE).pow m a b c d

/-- The traces of the powers of `𝔸` commute with every `E_ab`. -/
theorem commute_trace_pow (hE : IsGlFamily E) (m : ℕ) (a b : n) : Commute (E a b) (trace (of E ^ m)) :=
  ((isCovariant_of hE).pow m).commute_trace a b

/-- Crossing for the powers of `𝔸`: `(𝔸^{m+1})ᵀ = (𝔸ᵀ + p) (𝔸^m)ᵀ − tr 𝔸^m`. -/
theorem transpose_pow_succ (hE : IsGlFamily E) (m : ℕ) :
    (of E ^ (m + 1))ᵀ =
      ((of E)ᵀ + (Fintype.card n : R) • (1 : Matrix n n R)) * (of E ^ m)ᵀ - scalar n (trace (of E ^ m)) := by
  rw [pow_succ]
  exact ((isCovariant_of hE).pow m).transpose_mul_of

end Powers

section Polynomials

variable [Fintype n] [Algebra ℂ R] {E : n → n → R}

/-- Polynomials in `𝔸` with complex coefficients are covariant. -/
theorem isCovariant_aeval (hE : IsGlFamily E) (φ : ℂ[X]) : IsCovariant E (aeval (of E) φ) :=
  (isCovariant_of hE).aeval φ

/-- A matrix commutes with the polynomials in it. -/
theorem mul_aeval_comm (A : Matrix n n R) (φ : ℂ[X]) : A * aeval A φ = aeval A φ * A := by
  have h := congrArg (aeval A) (commute_X φ).eq
  simpa using h

/-- Crossing for polynomials in `𝔸`: `(𝔸 φ(𝔸))ᵀ = (𝔸ᵀ + p) φ(𝔸)ᵀ − tr φ(𝔸)`. -/
theorem transpose_mul_aeval (hE : IsGlFamily E) (φ : ℂ[X]) :
    (of E * aeval (of E) φ)ᵀ =
      ((of E)ᵀ + (Fintype.card n : R) • (1 : Matrix n n R)) * (aeval (of E) φ)ᵀ
        - scalar n (trace (aeval (of E) φ)) := by
  rw [mul_aeval_comm]
  exact (isCovariant_aeval hE φ).transpose_mul_of

/-- `tr φ(𝔸)` commutes with every `E_ab`. -/
theorem commute_trace_aeval (hE : IsGlFamily E) (φ : ℂ[X]) (a b : n) :
    Commute (E a b) (trace (aeval (of E) φ)) :=
  (isCovariant_aeval hE φ).commute_trace a b

/-- The divided difference of `c` at `v`: the polynomial `q` with `(v − X) q = c(v) − c` (`divDiff_spec`),
that is `q = (c − c(v)) / (X − v)`. -/
def divDiff (c : ℂ[X]) (v : ℂ) : ℂ[X] := (c - C (c.eval v)) /ₘ (X - C v)

/-- The defining equation of the divided difference: `(v − X) q = c(v) − c`. -/
theorem divDiff_spec (c : ℂ[X]) (v : ℂ) : (C v - X) * divDiff c v = C (c.eval v) - c := by
  have h : (X - C v) * divDiff c v = c - C (c.eval v) :=
    mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot])
  linear_combination -h

/-- With `G = q(𝔸)` for the divided difference `q`: `𝔸 G = v G − c(v) + c(𝔸)`. -/
theorem mul_aeval_divDiff (A : Matrix n n R) (c : ℂ[X]) (v : ℂ) :
    A * aeval A (divDiff c v) = v • aeval A (divDiff c v) - c.eval v • (1 : Matrix n n R) + aeval A c := by
  have h := congrArg (aeval A) (divDiff_spec c v)
  simp only [map_mul, map_sub, aeval_C, aeval_X, sub_mul, Algebra.algebraMap_eq_smul_one] at h
  rw [smul_mul_assoc, one_mul] at h
  calc A * aeval A (divDiff c v)
      = v • aeval A (divDiff c v) - (v • aeval A (divDiff c v) - A * aeval A (divDiff c v)) := by abel
    _ = _ := by rw [h]; abel

/-- Crossing for divided differences: with `G = q(𝔸)` for the divided difference `q` of `c` at `v`,
`(v − p) Gᵀ − 𝔸ᵀ Gᵀ = c(v) − c(𝔸)ᵀ − tr G`. -/
theorem divDiff_crossing (hE : IsGlFamily E) (c : ℂ[X]) (v : ℂ) :
    (v - (Fintype.card n : ℂ)) • (aeval (of E) (divDiff c v))ᵀ - (of E)ᵀ * (aeval (of E) (divDiff c v))ᵀ =
      c.eval v • (1 : Matrix n n R) - (aeval (of E) c)ᵀ - scalar n (trace (aeval (of E) (divDiff c v))) := by
  have h := transpose_mul_aeval hE (divDiff c v)
  rw [mul_aeval_divDiff, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] at h
  rw [sub_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul R]
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

end Polynomials

section Dual

variable {E : n → n → R}

/-- The dual family `E'_ab = −E_ba` of a gl-family is a gl-family. Its matrix is `−𝔸ᵀ` (`of_dual`). -/
theorem IsGlFamily.dual (hE : IsGlFamily E) : IsGlFamily fun a b => -E b a := by
  intro a b c d
  have h := hE b a d c
  simp only [neg_mul_neg, h, eq_comm (a := a) (b := d), eq_comm (a := c) (b := b)]
  split_ifs <;> abel

omit [DecidableEq n] in
/-- The matrix of the dual family is `−𝔸ᵀ`. -/
theorem of_dual (E : n → n → R) : (of fun a b => -E b a) = -(of E)ᵀ := by
  ext i j
  simp

variable [Fintype n] [Algebra ℂ R]

/-- Polynomials in `𝔸ᵀ` are covariant for the dual family. -/
theorem isCovariant_aeval_transpose (hE : IsGlFamily E) (ψ : ℂ[X]) :
    IsCovariant (fun a b => -E b a) (aeval (of E)ᵀ ψ) := by
  have h := (isCovariant_of hE.dual).neg
  rw [of_dual, neg_neg] at h
  exact h.aeval ψ

/-- Crossing for the dual family, written in terms of `𝔸ᵀ`: `(𝔸ᵀ ψ(𝔸ᵀ))ᵀ = (𝔸 − p) ψ(𝔸ᵀ)ᵀ + tr ψ(𝔸ᵀ)`. This is
`transpose_mul_aeval` for the family `E'_ab = −E_ba` and the polynomial `ψ(−X)`. -/
theorem transpose_mul_aeval_transpose (hE : IsGlFamily E) (ψ : ℂ[X]) :
    ((of E)ᵀ * aeval (of E)ᵀ ψ)ᵀ =
      (of E - (Fintype.card n : R) • (1 : Matrix n n R)) * (aeval (of E)ᵀ ψ)ᵀ
        + scalar n (trace (aeval (of E)ᵀ ψ)) := by
  have h := (isCovariant_aeval_transpose hE ψ).transpose_mul_of
  rw [of_dual, Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose,
    ← mul_aeval_comm] at h
  rw [← neg_inj, h, Matrix.add_mul, Matrix.sub_mul]
  simp only [Matrix.neg_mul]
  abel

/-- `tr ψ(𝔸ᵀ)` commutes with every `E_ab`. -/
theorem commute_trace_aeval_transpose (hE : IsGlFamily E) (ψ : ℂ[X]) (a b : n) :
    Commute (E a b) (trace (aeval (of E)ᵀ ψ)) := by
  have h := (isCovariant_aeval_transpose hE ψ).commute_trace b a
  simpa using h

end Dual

/-- The gl-families are not an empty notion: the matrix units `e_ab` of `Matrix n n ℂ` form one. -/
theorem isGlFamily_single [Fintype n] : IsGlFamily fun a b : n => Matrix.single a b (1 : ℂ) := by
  intro a b c d
  by_cases h1 : b = c <;> by_cases h2 : d = a
  · subst h1 h2
    simp
  · subst h1
    simp [Matrix.single_mul_single_of_ne, h2]
  · subst h2
    simp [Matrix.single_mul_single_of_ne, h1]
  · simp [Matrix.single_mul_single_of_ne, h1, h2]

end TheoryLayer.Proofs.DiscreteSeries.Crossing
