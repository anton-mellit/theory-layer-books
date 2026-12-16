import Mathlib
import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Proofs.LieAlgebra

/-!
# Right derivatives on groups of matrices (helper for `TheoryLayer.Proofs.FunctionsOnGroups`)

Untrusted proof code.

* `hasDerivAt_iff_eps_scalar`, `hasDerivAt_vec_iff_eps`: Mathlib's derivative at `0` of a curve of complex numbers
  (of vectors), with `ε` and `δ`, in the form of the book.
* `vcurve`: the curve of vectors of `ℂ` of a curve of the book's vectors, as a function of a real number of Mathlib.
* The bridges: `HasVectorDerivativeAtZero.hasDerivAt` (every coordinate has Mathlib's derivative),
  `hasVectorDerivativeAtZero_iff` (for finitely many coordinates, an equivalence with Mathlib's `HasDerivAt`),
  `hasVectorDerivativeAtZero_unique`, `isRightDerivative_iff`, `IsRightDerivative.unique`.
* The Lie algebra of a group of matrices is closed under negation (`lieAlgebra_neg_mem`) and, for a closed group,
  under addition (`lieAlgebra_add_mem_of_isClosed`, by the Lie product formula).
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnGroups

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.UnitaryGroup (matrixSpace)
open TheoryLayer.LieAlgebra (imag add smul neg lieAlgebra)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup zeroMatrix IsRealForm rightMove HasVectorDerivativeAtZero
  IsRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective toMatrix toMatrix_apply toMatrix_injective
  toMatrix_product toMatrix_identity)
open TheoryLayer.Proofs.LieAlgebra (toMatrix_add toMatrix_smul toMatrix_neg complexHom_add complexHom_mul
  complexHom_neg complexHom_ofReal complexHom_imag realEquiv_normSq exp_eq expCurve tendsto_trotter ofMatrix
  toMatrix_ofMatrix toMathlib_matrixSpace)
open TheoryLayer.Proofs.Topology1 (toMathlib)
open scoped _root_.Topology

/-- The assumption of the book `FunctionsOnGroups`: the claims of `LieAlgebra` hold. -/
scoped instance assumeLieAlgebra : TheoryLayer.LieAlgebra.Claims :=
  TheoryLayer.Proofs.LieAlgebra.claims

/-! ## Derivatives at `0`, with `ε` and `δ` -/

/-- **The derivative at `0` of a curve of complex numbers, with `ε` and `δ`**, in the form of the book. -/
theorem hasDerivAt_iff_eps_scalar (F : ℝ → ℂ) (D : ℂ) :
    HasDerivAt F D 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x * x < δ →
      Complex.normSq (F x - F 0 - (x : ℂ) * D) ≤ ε * (x * x) := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [sub_zero]
  have hentry : ∀ x : ℝ, F x - F 0 - x • D = F x - F 0 - (x : ℂ) * D := by
    intro x
    simp [Complex.real_smul]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (h (Real.sqrt_pos.2 hε))
    refine ⟨δ * δ, mul_pos hδ hδ, fun x hx => ?_⟩
    have hx' : dist x 0 < δ := by
      rw [Real.dist_0_eq_abs]
      have : |x| * |x| < δ * δ := by rw [abs_mul_abs_self]; exact hx
      nlinarith [abs_nonneg x]
    have h1 := hδ' hx'
    have h2 : ‖F x - F 0 - (x : ℂ) * D‖ ≤ Real.sqrt ε * |x| := by
      rw [← hentry, ← Real.norm_eq_abs]
      exact h1
    rw [Complex.normSq_eq_norm_sq]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs] at h3
    nlinarith
  · intro h c hc
    obtain ⟨δ, hδ, hδ'⟩ := h (c * c) (mul_pos hc hc)
    refine Metric.eventually_nhds_iff.2 ⟨Real.sqrt δ, Real.sqrt_pos.2 hδ, fun x hx => ?_⟩
    rw [Real.dist_0_eq_abs] at hx
    have hxx : x * x < δ := by
      have := Real.lt_sqrt (abs_nonneg x) |>.1 hx
      rwa [sq_abs, sq] at this
    rw [hentry]
    have h1 := hδ' x hxx
    rw [Complex.normSq_eq_norm_sq] at h1
    rw [Real.norm_eq_abs]
    have h2 : (c * |x|) ^ 2 = c * c * (x * x) := by rw [mul_pow, sq_abs]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans h2.ge)

/-- **The derivative at `0` of a curve of vectors, with `ε` and `δ`**, coordinate by coordinate. -/
theorem hasDerivAt_vec_iff_eps {J : Type} [Fintype J] (F : ℝ → J → ℂ) (D : J → ℂ) :
    HasDerivAt F D 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x * x < δ → ∀ a,
      Complex.normSq (F x a - F 0 a - (x : ℂ) * D a) ≤ ε * (x * x) := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [sub_zero]
  have hentry : ∀ (x : ℝ) a, (F x - F 0 - x • D) a = F x a - F 0 a - (x : ℂ) * D a := by
    intro x a
    simp [Complex.real_smul]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (h (Real.sqrt_pos.2 hε))
    refine ⟨δ * δ, mul_pos hδ hδ, fun x hx a => ?_⟩
    have hx' : dist x 0 < δ := by
      rw [Real.dist_0_eq_abs]
      have : |x| * |x| < δ * δ := by rw [abs_mul_abs_self]; exact hx
      nlinarith [abs_nonneg x]
    have h1 := hδ' hx'
    have h2 : ‖F x a - F 0 a - (x : ℂ) * D a‖ ≤ Real.sqrt ε * |x| := by
      rw [← hentry, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ a).trans h1
    rw [Complex.normSq_eq_norm_sq]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs] at h3
    nlinarith
  · intro h c hc
    obtain ⟨δ, hδ, hδ'⟩ := h (c * c) (mul_pos hc hc)
    refine Metric.eventually_nhds_iff.2 ⟨Real.sqrt δ, Real.sqrt_pos.2 hδ, fun x hx => ?_⟩
    rw [Real.dist_0_eq_abs] at hx
    have hxx : x * x < δ := by
      have := Real.lt_sqrt (abs_nonneg x) |>.1 hx
      rwa [sq_abs, sq] at this
    have hcx : 0 ≤ c * ‖x‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg hcx).2 fun a => ?_
    rw [hentry]
    have h1 := hδ' x hxx a
    rw [Complex.normSq_eq_norm_sq] at h1
    rw [Real.norm_eq_abs]
    have h2 : (c * |x|) ^ 2 = c * c * (x * x) := by rw [mul_pow, sq_abs]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans h2.ge)

/-! ## The book's derivative of a curve of vectors -/

section Vectors

variable {N : NumberSystem} {J : Type}

/-- The curve of vectors of `ℂ` of a curve `c` of the book's vectors, as a function of a real number of Mathlib. -/
noncomputable def vcurve (c : N.R → J → N.C) (x : ℝ) : J → ℂ :=
  fun a => complexHom N (c ((realEquiv N.R).symm x) a)

theorem vcurve_realEquiv (c : N.R → J → N.C) (t : N.R) (a : J) :
    vcurve c (realEquiv N.R t) a = complexHom N (c t a) := by
  simp [vcurve]

theorem vcurve_zero (c : N.R → J → N.C) (a : J) : vcurve c 0 a = complexHom N (c Arithmetic.zero a) := by
  have := vcurve_realEquiv c Arithmetic.zero a
  rwa [show realEquiv N.R Arithmetic.zero = 0 from map_zero (realEquiv N.R)] at this

/-- **The book's derivative at `0` of a curve of vectors, with `ε` and `δ` over Mathlib's numbers.** -/
theorem hasVectorDerivativeAtZero_iff_eps (c : N.R → J → N.C) (d : J → N.C) :
    HasVectorDerivativeAtZero c d ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x * x < δ → ∀ a,
      Complex.normSq (vcurve c x a - vcurve c 0 a - (x : ℂ) * complexHom N (d a)) ≤ ε * (x * x) := by
  have key : ∀ t a, realEquiv N.R (TheoryLayer.Numbers.Complex.normSq (Arithmetic.add (Arithmetic.add (c t a)
      (Arithmetic.neg (c Arithmetic.zero a))) (Arithmetic.neg (Arithmetic.mul (TheoryLayer.Numbers.Complex.ofReal t)
      (d a))))) = Complex.normSq (vcurve c (realEquiv N.R t) a - vcurve c 0 a -
        ((realEquiv N.R t : ℝ) : ℂ) * complexHom N (d a)) := by
    intro t a
    rw [realEquiv_normSq, complexHom_add, complexHom_add, complexHom_neg, complexHom_neg, complexHom_mul,
      complexHom_ofReal, vcurve_realEquiv, vcurve_zero]
    rfl
  have hmul : ∀ s t : N.R, realEquiv N.R (Arithmetic.mul s t) = realEquiv N.R s * realEquiv N.R t :=
    fun s t => map_mul (realEquiv N.R) s t
  have hzero : realEquiv N.R Arithmetic.zero = 0 := map_zero (realEquiv N.R)
  unfold HasVectorDerivativeAtZero
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ((realEquiv N.R).symm ε)
      (by rw [TheoryLayer.Proofs.LieAlgebra.lt_iff, hzero]; simpa using hε)
    rw [TheoryLayer.Proofs.LieAlgebra.lt_iff, hzero] at hδ
    refine ⟨realEquiv N.R δ, hδ, fun x hx a => ?_⟩
    obtain ⟨t, rfl⟩ := (realEquiv N.R).surjective x
    have h1 := h' t (by rw [TheoryLayer.Proofs.LieAlgebra.lt_iff, hmul]; exact hx) a
    rw [TheoryLayer.Proofs.LieAlgebra.le_iff, key, hmul, hmul] at h1
    simpa using h1
  · intro h ε hε
    rw [TheoryLayer.Proofs.LieAlgebra.lt_iff, hzero] at hε
    obtain ⟨δ, hδ, h'⟩ := h (realEquiv N.R ε) hε
    refine ⟨(realEquiv N.R).symm δ, by rw [TheoryLayer.Proofs.LieAlgebra.lt_iff, hzero]; simpa using hδ,
      fun t ht a => ?_⟩
    rw [TheoryLayer.Proofs.LieAlgebra.lt_iff, hmul] at ht
    have h1 := h' (realEquiv N.R t) (by simpa using ht) a
    rw [TheoryLayer.Proofs.LieAlgebra.le_iff, key, hmul, hmul]
    exact h1

/-- **Every coordinate of a curve with the book's derivative `d` at `0` has Mathlib's derivative** (any set of
coordinates). -/
theorem HasVectorDerivativeAtZero.hasDerivAt {c : N.R → J → N.C} {d : J → N.C}
    (h : HasVectorDerivativeAtZero c d) (a : J) :
    HasDerivAt (fun x => vcurve c x a) (complexHom N (d a)) 0 := by
  rw [hasDerivAt_iff_eps_scalar]
  intro ε hε
  obtain ⟨δ, hδ, h'⟩ := (hasVectorDerivativeAtZero_iff_eps c d).1 h ε hε
  exact ⟨δ, hδ, fun x hx => h' x hx a⟩

/-- **The book's derivative at `0` of a curve of vectors is Mathlib's** (`HasDerivAt` of `vcurve c`), for finitely
many coordinates. -/
theorem hasVectorDerivativeAtZero_iff [Fintype J] (c : N.R → J → N.C) (d : J → N.C) :
    HasVectorDerivativeAtZero c d ↔ HasDerivAt (vcurve c) (fun a => complexHom N (d a)) 0 :=
  (hasVectorDerivativeAtZero_iff_eps c d).trans (hasDerivAt_vec_iff_eps (vcurve c) _).symm

/-- The same as `hasVectorDerivativeAtZero_iff`, coordinate by coordinate. -/
theorem hasVectorDerivativeAtZero_iff_forall [Fintype J] (c : N.R → J → N.C) (d : J → N.C) :
    HasVectorDerivativeAtZero c d ↔ ∀ a, HasDerivAt (fun x => vcurve c x a) (complexHom N (d a)) 0 :=
  (hasVectorDerivativeAtZero_iff c d).trans hasDerivAt_pi

/-- **The book's derivative at `0` of a curve of vectors is unique.** -/
theorem hasVectorDerivativeAtZero_unique {c : N.R → J → N.C} {d d' : J → N.C}
    (h : HasVectorDerivativeAtZero c d) (h' : HasVectorDerivativeAtZero c d') : d = d' := by
  funext a
  exact complexHom_injective N
    ((HasVectorDerivativeAtZero.hasDerivAt h a).unique (HasVectorDerivativeAtZero.hasDerivAt h' a))

end Vectors

/-! ## Right derivatives -/

section Right

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J : Type} {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G)

/-- **The book's right derivative is Mathlib's derivative**, coordinate by coordinate: `f'` is the right derivative
of `f` in the direction `X` iff at every `g`, every coordinate of `x ↦ f(g exp(x X))` has derivative `f'(g)` at `0`
(here `x` runs over Mathlib's real numbers, through `realEquiv`). For finitely many coordinates. -/
theorem isRightDerivative_iff [Fintype J] (f : Elem G → J → N.C) (X : I → I → N.C) (hX : lieAlgebra G X)
    (f' : Elem G → J → N.C) :
    IsRightDerivative hG f X hX f' ↔ ∀ g a,
      HasDerivAt (fun x : ℝ => complexHom N (f (rightMove hG g X hX ((realEquiv N.R).symm x)) a))
        (complexHom N (f' g a)) 0 :=
  forall_congr' fun _ => hasVectorDerivativeAtZero_iff_forall _ _

/-- A right derivative gives Mathlib's derivatives, for any set of coordinates. -/
theorem IsRightDerivative.hasDerivAt {f : Elem G → J → N.C} {X : I → I → N.C} {hX : lieAlgebra G X}
    {f' : Elem G → J → N.C} (h : IsRightDerivative hG f X hX f') (g : Elem G) (a : J) :
    HasDerivAt (fun x : ℝ => complexHom N (f (rightMove hG g X hX ((realEquiv N.R).symm x)) a))
      (complexHom N (f' g a)) 0 :=
  HasVectorDerivativeAtZero.hasDerivAt (h g) a

/-- **The right derivative is unique.** -/
theorem IsRightDerivative.unique {f : Elem G → J → N.C} {X : I → I → N.C} {hX : lieAlgebra G X}
    {f' f'' : Elem G → J → N.C} (h : IsRightDerivative hG f X hX f') (h' : IsRightDerivative hG f X hX f'') :
    f' = f'' :=
  funext fun g => hasVectorDerivativeAtZero_unique (h g) (h' g)

end Right

/-! ## The Lie algebra of a group of matrices -/

section LieAlgebra

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I]

omit [TheoryLayer.Sets.Finite I] in
theorem toMatrix_zeroMatrix : toMatrix N (zeroMatrix N I) = 0 := by
  ext a b
  exact map_zero (complexHom N)

/-- `exp(t (−X)) = exp((−t) X)`. -/
theorem exp_neg (X : I → I → N.C) (t : N.R) :
    TheoryLayer.LieAlgebra.exp (neg X) t = TheoryLayer.LieAlgebra.exp X (Arithmetic.neg t) := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  apply toMatrix_injective N
  rw [exp_eq, exp_eq, toMatrix_neg, show realEquiv N.R (Arithmetic.neg t) = -realEquiv N.R t from
    map_neg (realEquiv N.R) t, neg_smul, smul_neg]

/-- **The Lie algebra is closed under negation.** -/
theorem lieAlgebra_neg_mem {G : Subset (I → I → N.C)} {X : I → I → N.C} (hX : lieAlgebra G X) :
    lieAlgebra G (neg X) := fun t => by
  rw [exp_neg]
  exact hX _

/-- The book's closed subsets of the space of matrices are the closed subsets of Mathlib's matrices. -/
theorem isClosed_matrix_iff (G : Subset (I → I → N.C)) :
    (let _ := matrixSpace N I; TheoryLayer.Topology.IsClosed G) ↔
      _root_.IsClosed {M : Matrix I I ℂ | G (ofMatrix N M)} := by
  show @TheoryLayer.Topology.IsClosed _ (matrixSpace N I) G ↔ _
  rw [@TheoryLayer.Proofs.Topology1.isClosed_iff _ (matrixSpace N I), toMathlib_matrixSpace,
    isClosed_induced_iff]
  have hof : ∀ A : I → I → N.C, ofMatrix N (toMatrix N A) = A := fun A =>
    toMatrix_injective N (toMatrix_ofMatrix N _)
  constructor
  · rintro ⟨t, ht, he⟩
    convert ht using 1
    ext M
    obtain ⟨A, rfl⟩ := TheoryLayer.Proofs.UnitaryGroup2.toMatrix_surjective N M
    have := congrArg (fun s : Set (I → I → N.C) => A ∈ s) he
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at this
    simp only [Set.mem_ofPred_eq, hof]
    exact Iff.of_eq this.symm
  · intro h
    refine ⟨_, h, ?_⟩
    ext A
    simp [hof]

/-- **The Lie algebra of a closed group of matrices is closed under addition**, by the Lie product formula. -/
theorem lieAlgebra_add_mem_of_isClosed {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G)
    (hc : let _ := matrixSpace N I; TheoryLayer.Topology.IsClosed G) {X Y : I → I → N.C}
    (hX : lieAlgebra G X) (hY : lieAlgebra G Y) : lieAlgebra G (add X Y) := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  have hS := (isClosed_matrix_iff G).1 hc
  have hof : ∀ A : I → I → N.C, ofMatrix N (toMatrix N A) = A := fun A =>
    toMatrix_injective N (toMatrix_ofMatrix N _)
  have hmem : ∀ A, G A → toMatrix N A ∈ {M : Matrix I I ℂ | G (ofMatrix N M)} := fun A hA => by
    simpa [hof] using hA
  have hpow : ∀ A, G A → ∀ n : ℕ, toMatrix N A ^ n ∈ {M : Matrix I I ℂ | G (ofMatrix N M)} := by
    intro A hA n
    induction n with
    | zero =>
      rw [pow_zero, ← toMatrix_identity N]
      exact hmem _ hG.one_mem
    | succ n ih =>
      rw [pow_succ]
      have h1 : G (ofMatrix N (toMatrix N A ^ n)) := ih
      have h2 := hmem _ (hG.mul_mem _ _ h1 hA)
      rwa [toMatrix_product, toMatrix_ofMatrix] at h2
  intro t
  have hlim := tendsto_trotter (toMatrix N X) (toMatrix N Y) (realEquiv N.R t)
  have hin : ∀ n : ℕ, (expCurve (toMatrix N X) (realEquiv N.R t / n) *
      expCurve (toMatrix N Y) (realEquiv N.R t / n)) ^ n ∈ {M : Matrix I I ℂ | G (ofMatrix N M)} := by
    intro n
    have e : ∀ (Z : I → I → N.C), expCurve (toMatrix N Z) (realEquiv N.R t / n) =
        toMatrix N (TheoryLayer.LieAlgebra.exp Z ((realEquiv N.R).symm (realEquiv N.R t / n))) := by
      intro Z
      rw [exp_eq, OrderRingIso.apply_symm_apply]
      rfl
    rw [e, e, ← toMatrix_product]
    exact hpow _ (hG.mul_mem _ _ (hX _) (hY _)) n
  have hlimS := hS.mem_of_tendsto hlim (Filter.Eventually.of_forall hin)
  have e2 : expCurve (toMatrix N X + toMatrix N Y) (realEquiv N.R t) =
      toMatrix N (TheoryLayer.LieAlgebra.exp (add X Y) t) := by
    rw [exp_eq, toMatrix_add]
    rfl
  rw [e2] at hlimS
  simpa [hof] using hlimS

end LieAlgebra

end TheoryLayer.Proofs.FunctionsOnGroups
