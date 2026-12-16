import Mathlib
import TheoryLayer.Proofs.Logic
import TheoryLayer.Books.LieAlgebra
import TheoryLayer.Proofs.Representations
import TheoryLayer.Proofs.LieAlgebra.Analysis
import TheoryLayer.Proofs.LieAlgebra.Representation

/-!
# Proofs for the book `TheoryLayer.Books.LieAlgebra`

Untrusted proof code. The book assumes the claims of the book `Representations`; the assumption is provided from their
proofs (`assumeRepresentations`), and the first, second and third claims of the book, once proved, by the scoped
instances `assumeClaims1`, `assumeClaims2` and `assumeClaims3`.

A curve `f` of the book's matrices becomes the curve `curve f : ℝ → Matrix I I ℂ` of Mathlib's matrices (through
`realEquiv` and `toMatrix`). The book's derivative at `0` is Mathlib's `HasDerivAt` of this curve
(`hasDerivativeAtZero_iff`), the book's exponential is Mathlib's `NormedSpace.exp (t • X)` (`exp_eq`), and the analysis
is done in the helper `TheoryLayer.Proofs.LieAlgebra.Analysis`, with Mathlib only:

* uniqueness of the exponential: a one-parameter group with derivative `X` at `0` is `t ↦ exp(t X)`;
* the Lie algebra of `U(I)`: `exp(t X)` is unitary for all `t` if and only if `X* = −X`;
* existence of the derivative of a representation: a continuous one-parameter group of matrices is differentiable
  (by integrating it);
* the complexified derivative: the decomposition `Z = A + i B` with `A* = −A`, `B* = −B` exists and is unique;
* the last claims: the book's representation is a continuous representation of Mathlib's unitary matrices
  (`repMatrix`, `isContRep_repMatrix`), and its complexified derivative is complex linear and respects commutators,
  proved in the helper `TheoryLayer.Proofs.LieAlgebra.Representation` (Lie product formula, equivariance).

For later use, for every proof of the claims of the book: `exp_eq`, `hasDerivativeAtZero_iff`, `derivative_eq`,
`derivative_eq_of_hasFDerivAt` and `complexDerivative_eq` (the derivative of a representation `g ↦ F(g)`, for a function
`F` of complex matrices with complex derivative `L` at `1`, is `Z ↦ L(Z)`).
-/

noncomputable section

namespace TheoryLayer.Proofs.LieAlgebra

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.UnitaryGroup (conj adjoint unitary U unitaryGroup matrixSpace unitarySpace)
open TheoryLayer.LieAlgebra (imag add smul neg HasDerivativeAtZero IsOneParameterGroup IsExponential lieAlgebra
  IsUnitaryRepresentation IsDerivativeOf derivative IsComplexDerivative complexDerivative bracket)
open TheoryLayer.Topology (functionSpace complexSpace)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup1
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective complexHom_surjective complexHom_conj
  toMatrix toMatrix_apply toMatrix_injective toMatrix_product toMatrix_adjoint toMatrix_identity unitary_iff_toMatrix
  mul_val one_val unitaryMap toMathlib_unitarySpace)
open TheoryLayer.Proofs.Topology1 (toMathlib continuous_iff)
open TheoryLayer.Proofs.Topology2 (complexMap toMathlib_functionSpace toMathlib_complexSpace)
open TheoryLayer.Proofs.Representations (complexEquiv)
open scoped _root_.Topology

/-- The assumption of the book `LieAlgebra`: the claims of the book `Representations`. -/
scoped instance assumeRepresentations : TheoryLayer.Representations.Claims :=
  TheoryLayer.Proofs.Representations.claims

/-! ## Numbers -/

section Numbers

variable {N : NumberSystem}

theorem lt_iff (a b : N.R) : TheoryLayer.Numbers.Order.lt a b ↔ realEquiv N.R a < realEquiv N.R b :=
  (lt_def a b).trans (map_lt_map_iff (realEquiv N.R)).symm

theorem le_iff (a b : N.R) :
    (TheoryLayer.Numbers.Order.lt a b ∨ a = b) ↔ realEquiv N.R a ≤ realEquiv N.R b :=
  (le_def a b).trans (map_le_map_iff (realEquiv N.R)).symm

theorem complexHom_add (z w : N.C) : complexHom N (Arithmetic.add z w) = complexHom N z + complexHom N w :=
  map_add (complexHom N) z w

theorem complexHom_mul (z w : N.C) : complexHom N (Arithmetic.mul z w) = complexHom N z * complexHom N w :=
  map_mul (complexHom N) z w

theorem complexHom_neg (z : N.C) : complexHom N (Arithmetic.neg z) = -complexHom N z :=
  map_neg (complexHom N) z

theorem complexHom_ofReal (t : N.R) :
    complexHom N (TheoryLayer.Numbers.Complex.ofReal t) = ((realEquiv N.R t : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · show realEquiv N.R Arithmetic.zero = 0
    exact map_zero (realEquiv N.R)

theorem complexHom_imag : complexHom N (imag N) = Complex.I := by
  apply Complex.ext
  · show realEquiv N.R Arithmetic.zero = 0
    exact map_zero (realEquiv N.R)
  · show realEquiv N.R Arithmetic.one = 1
    exact map_one (realEquiv N.R)

theorem realEquiv_normSq (z : N.C) :
    realEquiv N.R (TheoryLayer.Numbers.Complex.normSq z) = Complex.normSq (complexHom N z) := by
  rw [Complex.normSq_apply]
  show realEquiv N.R (z.re * z.re + z.im * z.im) = _
  rw [map_add, map_mul, map_mul]
  rfl

theorem complexEquiv_apply (z : N.C) : complexEquiv N z = complexHom N z := rfl

theorem complexHom_symm (c : ℂ) : complexHom N ((complexEquiv N).symm c) = c :=
  (complexEquiv N).apply_symm_apply c

end Numbers

/-! ## Matrices -/

section Matrices

variable (N : NumberSystem) {I : Type}

/-- A matrix of Mathlib over `ℂ` as a matrix over the book's complex numbers: the inverse of `toMatrix`. -/
noncomputable def ofMatrix (M : Matrix I I ℂ) : I → I → N.C := fun a b => (complexEquiv N).symm (M a b)

theorem toMatrix_ofMatrix (M : Matrix I I ℂ) : toMatrix N (ofMatrix N M) = M := by
  ext a b
  exact complexHom_symm (M a b)

variable {N}

theorem toMatrix_add (A B : I → I → N.C) : toMatrix N (add A B) = toMatrix N A + toMatrix N B := by
  ext a b
  exact complexHom_add (A a b) (B a b)

theorem toMatrix_smul (c : N.C) (A : I → I → N.C) : toMatrix N (smul c A) = complexHom N c • toMatrix N A := by
  ext a b
  exact complexHom_mul c (A a b)

theorem toMatrix_neg (A : I → I → N.C) : toMatrix N (neg A) = -toMatrix N A := by
  ext a b
  exact complexHom_neg (A a b)

/-- The curve of Mathlib's matrices of a curve `f` of the book's matrices, as a function of a real number of
Mathlib. -/
noncomputable def curve {J : Type} (f : N.R → J → J → N.C) (x : ℝ) : Matrix J J ℂ :=
  toMatrix N (f ((realEquiv N.R).symm x))

theorem curve_realEquiv {J : Type} (f : N.R → J → J → N.C) (t : N.R) :
    curve f (realEquiv N.R t) = toMatrix N (f t) := by
  simp [curve]

theorem curve_zero {J : Type} (f : N.R → J → J → N.C) : curve f 0 = toMatrix N (f Arithmetic.zero) := by
  have := curve_realEquiv f Arithmetic.zero
  rwa [show realEquiv N.R Arithmetic.zero = 0 from map_zero (realEquiv N.R)] at this

/-- **The book's derivative at `0`, in terms of `ε` and `δ` over Mathlib's real numbers.** -/
theorem hasDerivativeAtZero_iff_eps (f : N.R → I → I → N.C) (D : I → I → N.C) :
    HasDerivativeAtZero f D ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x * x < δ → ∀ a b,
      Complex.normSq (curve f x a b - curve f 0 a b - (x : ℂ) * toMatrix N D a b) ≤ ε * (x * x) := by
  have key : ∀ t a b, realEquiv N.R (TheoryLayer.Numbers.Complex.normSq (Arithmetic.add (Arithmetic.add (f t a b)
      (Arithmetic.neg (f Arithmetic.zero a b))) (Arithmetic.neg (Arithmetic.mul (TheoryLayer.Numbers.Complex.ofReal t)
      (D a b))))) = Complex.normSq (curve f (realEquiv N.R t) a b - curve f 0 a b -
        ((realEquiv N.R t : ℝ) : ℂ) * toMatrix N D a b) := by
    intro t a b
    rw [realEquiv_normSq, complexHom_add, complexHom_add, complexHom_neg, complexHom_neg, complexHom_mul,
      complexHom_ofReal, curve_realEquiv, curve_zero]
    rfl
  have hmul : ∀ s t : N.R, realEquiv N.R (Arithmetic.mul s t) = realEquiv N.R s * realEquiv N.R t :=
    fun s t => map_mul (realEquiv N.R) s t
  have hzero : realEquiv N.R Arithmetic.zero = 0 := map_zero (realEquiv N.R)
  unfold HasDerivativeAtZero
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ((realEquiv N.R).symm ε) (by rw [lt_iff, hzero]; simpa using hε)
    rw [lt_iff, hzero] at hδ
    refine ⟨realEquiv N.R δ, hδ, fun x hx a b => ?_⟩
    obtain ⟨t, rfl⟩ := (realEquiv N.R).surjective x
    have h1 := h' t (by rw [lt_iff, hmul]; exact hx) a b
    rw [le_iff, key, hmul, hmul] at h1
    simpa using h1
  · intro h ε hε
    rw [lt_iff, hzero] at hε
    obtain ⟨δ, hδ, h'⟩ := h (realEquiv N.R ε) hε
    refine ⟨(realEquiv N.R).symm δ, by rw [lt_iff, hzero]; simpa using hδ, fun t ht a b => ?_⟩
    rw [lt_iff, hmul] at ht
    have h1 := h' (realEquiv N.R t) (by simpa using ht) a b
    rw [le_iff, key, hmul, hmul]
    exact h1

variable [_root_.Finite I]

/-- **The book's derivative at `0` is Mathlib's** (`HasDerivAt`), for the curve `curve f` of Mathlib's matrices. -/
theorem hasDerivativeAtZero_iff (f : N.R → I → I → N.C) (D : I → I → N.C) :
    HasDerivativeAtZero f D ↔ HasDerivAt (curve f) (toMatrix N D) 0 :=
  (hasDerivativeAtZero_iff_eps f D).trans (hasDerivAt_iff_eps (fun x => (curve f x : I → I → ℂ)) _).symm

end Matrices

/-! ## One-parameter groups and the exponential -/

section Exponential

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I]

theorem realEquiv_symm_add (x y : ℝ) :
    (realEquiv N.R).symm (x + y) = Arithmetic.add ((realEquiv N.R).symm x) ((realEquiv N.R).symm y) :=
  map_add (realEquiv N.R).symm x y

/-- The curve of Mathlib's matrices of a one-parameter group of the book is a one-parameter group. -/
theorem curve_oneParameterGroup {f : N.R → I → I → N.C} (h : IsOneParameterGroup f) :
    curve f 0 = 1 ∧ ∀ x y, curve f (x + y) = curve f x * curve f y := by
  refine ⟨?_, fun x y => ?_⟩
  · rw [curve_zero, h.1, toMatrix_identity]
  · simp only [curve]
    rw [realEquiv_symm_add, h.2, toMatrix_product]

/-- **The book's exponential in terms of Mathlib**: `γ` is the exponential of `X` if and only if its curve of
Mathlib's matrices is `t ↦ exp(t X)`. -/
theorem isExponential_iff (X : I → I → N.C) (γ : N.R → I → I → N.C) :
    IsExponential X γ ↔ curve γ = expCurve (toMatrix N X) := by
  constructor
  · rintro ⟨hg, hd⟩
    obtain ⟨h0, hadd⟩ := curve_oneParameterGroup hg
    exact eq_expCurve h0 hadd ((hasDerivativeAtZero_iff γ X).1 hd)
  · intro h
    have hγ : ∀ t, toMatrix N (γ t) = expCurve (toMatrix N X) (realEquiv N.R t) := fun t => by
      rw [← curve_realEquiv, h]
    refine ⟨⟨?_, fun s t => ?_⟩, ?_⟩
    · apply toMatrix_injective N
      rw [hγ, toMatrix_identity, show realEquiv N.R Arithmetic.zero = 0 from map_zero (realEquiv N.R),
        expCurve_zero]
    · apply toMatrix_injective N
      rw [toMatrix_product, hγ, hγ, hγ, show realEquiv N.R (Arithmetic.add s t) = realEquiv N.R s + realEquiv N.R t
        from map_add (realEquiv N.R) s t, expCurve_add]
    · rw [hasDerivativeAtZero_iff, h]
      exact hasDerivAt_expCurve_zero _

/-- **The book's exponential is Mathlib's**: `exp(t X)` is `NormedSpace.exp (t • X)` (as a curve of Mathlib's
matrices). This holds for every proof of the first claims. -/
theorem exp_eq_expCurve [TheoryLayer.LieAlgebra.Claims1] (X : I → I → N.C) (t : N.R) :
    toMatrix N (TheoryLayer.LieAlgebra.exp X t) = expCurve (toMatrix N X) (realEquiv N.R t) := by
  have h := (isExponential_iff X _).1
    (TheoryLayer.Proofs.Logic.the_spec (TheoryLayer.LieAlgebra.Claims1.exponentialExistsUnique N I X))
  rw [← curve_realEquiv]
  exact congrFun h _

/-- **The book's exponential is Mathlib's** `NormedSpace.exp`. -/
theorem exp_eq [TheoryLayer.LieAlgebra.Claims1] (X : I → I → N.C) (t : N.R) :
    toMatrix N (TheoryLayer.LieAlgebra.exp X t) = NormedSpace.exp ((realEquiv N.R t) • toMatrix N X) :=
  exp_eq_expCurve X t

theorem curve_exp [TheoryLayer.LieAlgebra.Claims1] (X : I → I → N.C) :
    curve (TheoryLayer.LieAlgebra.exp X) = expCurve (toMatrix N X) := by
  funext x
  have := exp_eq_expCurve X ((realEquiv N.R).symm x)
  rwa [OrderRingIso.apply_symm_apply] at this

omit [Fintype I] [DecidableEq I] in
theorem isExponential_exp [TheoryLayer.LieAlgebra.Claims1] (X : I → I → N.C) :
    IsExponential X (TheoryLayer.LieAlgebra.exp X) :=
  TheoryLayer.Proofs.Logic.the_spec (TheoryLayer.LieAlgebra.Claims1.exponentialExistsUnique N I X)

end Exponential

theorem exponentialExistsUnique : TheoryLayer.LieAlgebra.ExponentialExistsUnique := by
  intro N I _ X
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  refine ⟨fun t => ofMatrix N (expCurve (toMatrix N X) (realEquiv N.R t)), ?_, fun γ hγ => ?_⟩
  · show IsExponential X _
    rw [isExponential_iff]
    funext x
    simp [curve, toMatrix_ofMatrix]
  · have hγ : IsExponential X γ := hγ
    rw [isExponential_iff] at hγ
    funext t
    apply toMatrix_injective N
    rw [toMatrix_ofMatrix, ← curve_realEquiv, hγ]

/-- The first claims of the book `TheoryLayer.Books.LieAlgebra`, under its assumption (the claims of the book
`Representations`). -/
theorem claims1 : TheoryLayer.LieAlgebra.Claims1 where
  representations := assumeRepresentations
  exponentialExistsUnique := exponentialExistsUnique

/-- The first claims of `LieAlgebra` hold. -/
scoped instance assumeClaims1 : TheoryLayer.LieAlgebra.Claims1 := claims1

/-! ## The Lie algebra of `U(I)` -/

/-- **The book's Lie algebra of `U(I)` in terms of Mathlib**: the matrices `X` with `X* = −X`. This holds for every
proof of the first claims. -/
theorem lieAlgebra_unitary_iff [TheoryLayer.LieAlgebra.Claims1] {N : NumberSystem} {I : Type}
    [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] (X : I → I → N.C) :
    lieAlgebra (unitary N I) X ↔ star (toMatrix N X) = -toMatrix N X := by
  rw [← unitary_expCurve_iff]
  show (∀ t, unitary N I (TheoryLayer.LieAlgebra.exp X t)) ↔ _
  simp_rw [unitary_iff_toMatrix, exp_eq_expCurve]
  constructor
  · intro h x
    have := h ((realEquiv N.R).symm x)
    rwa [OrderRingIso.apply_symm_apply] at this
  · intro h t
    exact h _

theorem adjoint_eq_neg_iff {N : NumberSystem} {I : Type} (X : I → I → N.C) :
    adjoint X = neg X ↔ star (toMatrix N X) = -toMatrix N X := by
  rw [← toMatrix_adjoint, ← toMatrix_neg]
  exact (toMatrix_injective N).eq_iff.symm

theorem unitaryLieAlgebra : TheoryLayer.LieAlgebra.UnitaryLieAlgebra := by
  intro N I _ X
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  have h1 := lieAlgebra_unitary_iff X
  have h2 := adjoint_eq_neg_iff X
  exact ⟨fun h => h2.2 (h1.1 h), fun h => h1.2 (h2.1 h)⟩

/-! ## Derivatives of representations -/

section Representations

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I]

/-- The book's topology of the complex matrices is induced from Mathlib's matrices by `toMatrix`. -/
theorem toMathlib_matrixSpace (J : Type) [TheoryLayer.Sets.Finite J] :
    @toMathlib (J → J → N.C) (matrixSpace N J) =
      TopologicalSpace.induced (toMatrix N) (inferInstance : _root_.TopologicalSpace (Matrix J J ℂ)) := by
  show @toMathlib _ (@functionSpace _ J (J → N.C) (@functionSpace _ J N.C (complexSpace N))) = _
  rw [@toMathlib_functionSpace J (J → N.C) (@functionSpace _ J N.C (complexSpace N)),
    @toMathlib_functionSpace J N.C (complexSpace N), toMathlib_complexSpace]
  let τ : _root_.TopologicalSpace N.C := TopologicalSpace.induced (complexMap N.R) inferInstance
  have hφ : Topology.IsInducing (complexMap N.R) := ⟨rfl⟩
  have h := (Topology.IsInducing.piMap fun _ : J => Topology.IsInducing.piMap fun _ : J => hφ).eq_induced
  rw [h]
  rfl

variable {J : Type} [TheoryLayer.Sets.Finite J]

/-- The book's representation `ρ` of `U(I)` as a representation of the book `Representations`. -/
theorem isRepresentation_of (ρ : U N I → J → J → N.C) (hρ : IsUnitaryRepresentation N I ρ) :
    @TheoryLayer.Representations.IsRepresentation _ N (U N I) J _ (unitaryGroup N I) (unitarySpace N I) ρ := hρ

/-- The curve `t ↦ ρ(exp(t X))` is a one-parameter group. -/
theorem isOneParameterGroup_rep [TheoryLayer.LieAlgebra.Claims1] (ρ : U N I → J → J → N.C)
    (hρ : IsUnitaryRepresentation N I ρ) (X : I → I → N.C) (hX : lieAlgebra (unitary N I) X) :
    IsOneParameterGroup (fun t => ρ ⟨TheoryLayer.LieAlgebra.exp X t, hX t⟩) := by
  have hρ' := isRepresentation_of ρ hρ
  let _ := unitaryGroup N I
  let _ := unitarySpace N I
  have hE := (isExponential_exp X).1
  refine ⟨?_, fun s t => ?_⟩
  · have : (⟨TheoryLayer.LieAlgebra.exp X Arithmetic.zero, hX _⟩ : U N I) = (unitaryGroup N I).one :=
      Elem.ext' (by rw [one_val]; exact hE.1)
    show ρ _ = _
    rw [this]
    exact hρ'.map_one
  · have : (⟨TheoryLayer.LieAlgebra.exp X (Arithmetic.add s t), hX _⟩ : U N I) =
        (unitaryGroup N I).mul ⟨TheoryLayer.LieAlgebra.exp X s, hX s⟩ ⟨TheoryLayer.LieAlgebra.exp X t, hX t⟩ :=
      Elem.ext' (by rw [mul_val]; exact hE.2 s t)
    show ρ _ = _
    rw [this]
    exact hρ'.map_mul _ _

/-- The curve `t ↦ ρ(exp(t X))` is continuous. -/
theorem continuous_curve_rep [TheoryLayer.LieAlgebra.Claims1] [Fintype I] [DecidableEq I]
    (ρ : U N I → J → J → N.C) (hρ : IsUnitaryRepresentation N I ρ) (X : I → I → N.C)
    (hX : lieAlgebra (unitary N I) X) :
    Continuous (curve (fun t => ρ ⟨TheoryLayer.LieAlgebra.exp X t, hX t⟩)) := by
  have hc : @TheoryLayer.Topology.Continuous (U N I) (J → J → N.C) (unitarySpace N I) (matrixSpace N J) ρ :=
    letI := unitaryGroup N I
    letI := unitarySpace N I
    (isRepresentation_of ρ hρ).continuous
  rw [@continuous_iff _ _ (unitarySpace N I) (matrixSpace N J), toMathlib_unitarySpace, toMathlib_matrixSpace]
    at hc
  let τ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
  have hc2 : Continuous (toMatrix N ∘ ρ) := (continuous_induced_rng (f := toMatrix N) (g := ρ)).1 hc
  let g : ℝ → U N I := fun x => ⟨TheoryLayer.LieAlgebra.exp X ((realEquiv N.R).symm x), hX _⟩
  have hg : Continuous g := by
    refine continuous_induced_rng.2 ?_
    have : (unitaryMap N I ∘ g) = expCurve (toMatrix N X) := by
      rw [← curve_exp X]
      rfl
    rw [this]
    exact continuous_expCurve _
  exact hc2.comp hg

end Representations

theorem derivativeExistsUnique : TheoryLayer.LieAlgebra.DerivativeExistsUnique := by
  intro N I _ J _ ρ hρ X hX
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  have := finite_of_finite J
  let := Fintype.ofFinite J
  obtain ⟨h0, hadd⟩ := curve_oneParameterGroup (isOneParameterGroup_rep ρ hρ X hX)
  obtain ⟨D, hD⟩ := exists_hasDerivAt_of_continuous (continuous_curve_rep ρ hρ X hX) h0 hadd
  refine ⟨ofMatrix N D, ?_, fun D' hD' => ?_⟩
  · show HasDerivativeAtZero _ _
    rw [hasDerivativeAtZero_iff, toMatrix_ofMatrix]
    exact hD
  · have hD' : HasDerivativeAtZero _ D' := hD'
    apply toMatrix_injective N
    rw [toMatrix_ofMatrix]
    open scoped Matrix.Norms.Operator in
    exact ((hasDerivativeAtZero_iff _ _).1 hD').unique hD

/-- The second claims of the book `TheoryLayer.Books.LieAlgebra`. -/
theorem claims2 : TheoryLayer.LieAlgebra.Claims2 where
  claims1 := assumeClaims1
  unitaryLieAlgebra := unitaryLieAlgebra
  derivativeExistsUnique := derivativeExistsUnique

/-- The second claims of `LieAlgebra` hold. -/
scoped instance assumeClaims2 : TheoryLayer.LieAlgebra.Claims2 := claims2

/-! ## The complexified derivative

The decomposition `Z = A + i B` (`decompose`, `decompose_unique`) is in the helper
`TheoryLayer.Proofs.LieAlgebra.Representation`. -/

theorem complexDerivativeExistsUnique : TheoryLayer.LieAlgebra.ComplexDerivativeExistsUnique := by
  intro N I _ J _ ρ hρ Z
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  obtain ⟨hA', hB', hZ'⟩ := decompose (toMatrix N Z)
  set A' : Matrix I I ℂ := (1 / 2 : ℂ) • (toMatrix N Z - star (toMatrix N Z))
  set B' : Matrix I I ℂ := (-Complex.I / 2) • (toMatrix N Z + star (toMatrix N Z))
  have hA : lieAlgebra (unitary N I) (ofMatrix N A') :=
    (lieAlgebra_unitary_iff _).2 (by rw [toMatrix_ofMatrix]; exact hA')
  have hB : lieAlgebra (unitary N I) (ofMatrix N B') :=
    (lieAlgebra_unitary_iff _).2 (by rw [toMatrix_ofMatrix]; exact hB')
  have hdecomp : ∀ A B : I → I → N.C,
      Z = add A (smul (imag N) B) ↔ toMatrix N Z = toMatrix N A + Complex.I • toMatrix N B := by
    intro A B
    rw [← complexHom_imag, ← toMatrix_smul, ← toMatrix_add]
    exact (toMatrix_injective N).eq_iff.symm
  refine ⟨add (derivative ρ hρ (ofMatrix N A') hA) (smul (imag N) (derivative ρ hρ (ofMatrix N B') hB)),
    ⟨ofMatrix N A', hA, ofMatrix N B', hB, ?_, rfl⟩, ?_⟩
  · rw [hdecomp, toMatrix_ofMatrix, toMatrix_ofMatrix]
    exact hZ'.symm
  · rintro D ⟨A, hA1, B, hB1, hZ, rfl⟩
    rw [hdecomp] at hZ
    obtain ⟨e1, e2⟩ := decompose_unique ((lieAlgebra_unitary_iff A).1 hA1) ((lieAlgebra_unitary_iff B).1 hB1) hA'
      hB' (hZ.symm.trans hZ'.symm)
    obtain rfl : A = ofMatrix N A' := toMatrix_injective N (e1.trans (toMatrix_ofMatrix N A').symm)
    obtain rfl : B = ofMatrix N B' := toMatrix_injective N (e2.trans (toMatrix_ofMatrix N B').symm)
    rfl

/-- The third claims of the book `TheoryLayer.Books.LieAlgebra`. -/
theorem claims3 : TheoryLayer.LieAlgebra.Claims3 where
  claims2 := assumeClaims2
  complexDerivativeExistsUnique := complexDerivativeExistsUnique

/-- The third claims of `LieAlgebra` hold. -/
scoped instance assumeClaims3 : TheoryLayer.LieAlgebra.Claims3 := claims3

/-! ## Derivatives of representations in terms of Mathlib

These hold for every proof of the claims of the book. -/

section Bridge

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I]
  {J : Type} [TheoryLayer.Sets.Finite J] [Fintype J]

omit [Fintype I] [DecidableEq I] in
/-- **The book's derivative `dρ(X)` is Mathlib's derivative at `0`** of the curve `x ↦ ρ(exp(x X))` of Mathlib's
matrices. -/
theorem derivative_eq [TheoryLayer.LieAlgebra.Claims2] (ρ : U N I → J → J → N.C)
    (hρ : IsUnitaryRepresentation N I ρ) (X : I → I → N.C) (hX : lieAlgebra (unitary N I) X) :
    HasDerivAt (curve (fun t => ρ ⟨TheoryLayer.LieAlgebra.exp X t, hX t⟩)) (toMatrix N (derivative ρ hρ X hX)) 0 :=
  (hasDerivativeAtZero_iff _ _).1
    (TheoryLayer.Proofs.Logic.the_spec (TheoryLayer.LieAlgebra.Claims2.derivativeExistsUnique N I J ρ hρ X hX))

/-- **The derivative of a representation which is a differentiable function of the matrix**: if
`ρ(g) = F(g)` for a function `F` of complex matrices with derivative `L` at `1`, then `dρ(X) = L(X)`. -/
theorem derivative_eq_of_hasFDerivAt [TheoryLayer.LieAlgebra.Claims2] (ρ : U N I → J → J → N.C)
    (hρ : IsUnitaryRepresentation N I ρ) (F : Matrix I I ℂ → Matrix J J ℂ) (L : Matrix I I ℂ →L[ℂ] Matrix J J ℂ)
    (hF : HasFDerivAt F L 1) (hρF : ∀ g : U N I, toMatrix N (ρ g) = F (toMatrix N g.val)) (X : I → I → N.C)
    (hX : lieAlgebra (unitary N I) X) : toMatrix N (derivative ρ hρ X hX) = L (toMatrix N X) := by
  have hc : curve (fun t => ρ ⟨TheoryLayer.LieAlgebra.exp X t, hX t⟩) = F ∘ expCurve (toMatrix N X) := by
    funext x
    show toMatrix N (ρ _) = _
    rw [hρF, ← curve_exp X]
    rfl
  have h1 := derivative_eq ρ hρ X hX
  rw [hc] at h1
  have hF' : HasFDerivAt F L (expCurve (toMatrix N X) 0) := by rw [expCurve_zero]; exact hF
  open scoped Matrix.Norms.Operator in
  exact h1.unique ((hF'.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) (hasDerivAt_expCurve_zero (toMatrix N X)))

/-- **The derivative `dρ(Z)` at a complex matrix of a representation which is a differentiable function of the
matrix**: if `ρ(g) = F(g)` for a function `F` of complex matrices with complex derivative `L` at `1`, then
`dρ(Z) = L(Z)` for every complex matrix `Z`. -/
theorem complexDerivative_eq [TheoryLayer.LieAlgebra.Claims3] (ρ : U N I → J → J → N.C)
    (hρ : IsUnitaryRepresentation N I ρ) (F : Matrix I I ℂ → Matrix J J ℂ) (L : Matrix I I ℂ →L[ℂ] Matrix J J ℂ)
    (hF : HasFDerivAt F L 1) (hρF : ∀ g : U N I, toMatrix N (ρ g) = F (toMatrix N g.val)) (Z : I → I → N.C) :
    toMatrix N (complexDerivative ρ hρ Z) = L (toMatrix N Z) := by
  obtain ⟨A, hA, B, hB, hZ, hD⟩ :=
    TheoryLayer.Proofs.Logic.the_spec (TheoryLayer.LieAlgebra.Claims3.complexDerivativeExistsUnique N I J ρ hρ Z)
  show toMatrix N (TheoryLayer.Logic.the _) = _
  rw [hD, toMatrix_add, toMatrix_smul, derivative_eq_of_hasFDerivAt ρ hρ F L hF hρF A hA,
    derivative_eq_of_hasFDerivAt ρ hρ F L hF hρF B hB, hZ, toMatrix_add, toMatrix_smul, map_add, map_smul]

end Bridge

/-! ## The derivative is a representation of the Lie algebra

The book's representation `ρ` becomes the function `repMatrix ρ` of Mathlib's matrices (`ρ` on the unitary matrices,
`0` elsewhere), a continuous representation of the unitary group in the sense of the helper
`TheoryLayer.Proofs.LieAlgebra.Representation` (`isContRep_repMatrix`). The book's derivatives are those of the helper
(`toMatrix_derivative`, `toMatrix_complexDerivative`), which proves the last claims with Mathlib. -/

section Representation

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I]
  {J : Type} [TheoryLayer.Sets.Finite J] [Fintype J] [DecidableEq J]

omit [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] in
theorem ofMatrix_toMatrix (A : I → I → N.C) : ofMatrix N (toMatrix N A) = A :=
  toMatrix_injective N (toMatrix_ofMatrix N _)

theorem unitary_ofMatrix {M : Matrix I I ℂ} (hM : M ∈ unitarySet I) : unitary N I (ofMatrix N M) :=
  (unitary_iff_toMatrix N _).2 (by rw [toMatrix_ofMatrix]; exact hM)

variable (N) in
/-- A unitary matrix of Mathlib as an element of the book's `U(I)`. -/
noncomputable def toU {M : Matrix I I ℂ} (hM : M ∈ unitarySet I) : U N I := ⟨ofMatrix N M, unitary_ofMatrix hM⟩

theorem toMatrix_toU {M : Matrix I I ℂ} (hM : M ∈ unitarySet I) : toMatrix N (toU N hM).val = M :=
  toMatrix_ofMatrix N M

theorem toU_val (g : U N I) : toU N ((unitary_iff_toMatrix N g.val).1 g.mem) = g :=
  Elem.ext' (ofMatrix_toMatrix _)

open scoped Classical in
/-- **The book's representation `ρ` as a function of Mathlib's matrices**: `ρ` on the unitary matrices, `0`
elsewhere. -/
noncomputable def repMatrix (ρ : U N I → J → J → N.C) (M : Matrix I I ℂ) : Matrix J J ℂ :=
  if h : M ∈ unitarySet I then toMatrix N (ρ (toU N h)) else 0

omit [TheoryLayer.Sets.Finite J] [Fintype J] [DecidableEq J] in
theorem repMatrix_toU (ρ : U N I → J → J → N.C) {M : Matrix I I ℂ} (hM : M ∈ unitarySet I) :
    repMatrix ρ M = toMatrix N (ρ (toU N hM)) := by
  unfold repMatrix
  split_ifs
  rfl

omit [TheoryLayer.Sets.Finite J] [Fintype J] [DecidableEq J] in
theorem repMatrix_val (ρ : U N I → J → J → N.C) (g : U N I) : repMatrix ρ (toMatrix N g.val) = toMatrix N (ρ g) := by
  rw [repMatrix_toU ρ ((unitary_iff_toMatrix N g.val).1 g.mem), toU_val]

/-- **The book's representation is a continuous representation of the unitary group of Mathlib.** -/
theorem isContRep_repMatrix (ρ : U N I → J → J → N.C) (hρ : IsUnitaryRepresentation N I ρ) :
    IsContRep (repMatrix ρ) := by
  have hρ' := isRepresentation_of ρ hρ
  let _ := unitaryGroup N I
  let _ := unitarySpace N I
  refine ⟨?_, fun g hg h hh => ?_, ?_⟩
  · have h1 : (1 : Matrix I I ℂ) = toMatrix N ((unitaryGroup N I).one).val := by rw [one_val, toMatrix_identity]
    rw [h1, repMatrix_val]
    have := hρ'.map_one
    exact (congrArg (toMatrix N) this).trans (toMatrix_identity N)
  · have e : g * h = toMatrix N ((unitaryGroup N I).mul (toU N hg) (toU N hh)).val := by
      rw [mul_val, toMatrix_product, toMatrix_toU, toMatrix_toU]
    rw [e, repMatrix_val, repMatrix_toU ρ hg, repMatrix_toU ρ hh, ← toMatrix_product]
    exact congrArg (toMatrix N) (hρ'.map_mul _ _)
  · have hc : @TheoryLayer.Topology.Continuous (U N I) (J → J → N.C) (unitarySpace N I) (matrixSpace N J) ρ :=
      letI := unitaryGroup N I
      letI := unitarySpace N I
      hρ'.continuous
    rw [@continuous_iff _ _ (unitarySpace N I) (matrixSpace N J), toMathlib_unitarySpace, toMathlib_matrixSpace]
      at hc
    let τ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
    have hc2 : Continuous (toMatrix N ∘ ρ) := (continuous_induced_rng (f := toMatrix N) (g := ρ)).1 hc
    have hg : Continuous (fun x : unitarySet I => toU N x.2) := by
      refine continuous_induced_rng.2 ?_
      have : (unitaryMap N I ∘ fun x : unitarySet I => toU N x.2) = Subtype.val :=
        funext fun x => toMatrix_toU x.2
      rw [this]
      exact continuous_subtype_val
    rw [continuousOn_iff_continuous_domRestrict]
    have : (unitarySet I).domRestrict (repMatrix ρ) = (toMatrix N ∘ ρ) ∘ fun x : unitarySet I => toU N x.2 :=
      funext fun x => repMatrix_toU ρ x.2
    rw [this]
    exact hc2.comp hg

/-- **The book's derivative `dρ(X)` is the derivative `dπ(X)` of the helper**, for `π = repMatrix ρ`. -/
theorem toMatrix_derivative [TheoryLayer.LieAlgebra.Claims2] (ρ : U N I → J → J → N.C)
    (hρ : IsUnitaryRepresentation N I ρ) (X : I → I → N.C) (hX : lieAlgebra (unitary N I) X) :
    toMatrix N (derivative ρ hρ X hX) = dRep (repMatrix ρ) (toMatrix N X) := by
  have hXs : IsSkew (toMatrix N X) := (lieAlgebra_unitary_iff X).1 hX
  have hc : curve (fun t => ρ ⟨TheoryLayer.LieAlgebra.exp X t, hX t⟩) =
      fun x => repMatrix ρ (expCurve (toMatrix N X) x) := by
    funext x
    show toMatrix N (ρ _) = _
    rw [← repMatrix_val]
    congr 1
    rw [← curve_exp X]
    rfl
  have h1 := derivative_eq ρ hρ X hX
  rw [hc] at h1
  open scoped Matrix.Norms.Operator in
  exact h1.unique (hasDerivAt_dRep (isContRep_repMatrix ρ hρ) hXs)

/-- **The book's complexified derivative `dρ(Z)` is the complexified derivative `dπ(Z)` of the helper**, for
`π = repMatrix ρ`. -/
theorem toMatrix_complexDerivative [TheoryLayer.LieAlgebra.Claims3] (ρ : U N I → J → J → N.C)
    (hρ : IsUnitaryRepresentation N I ρ) (Z : I → I → N.C) :
    toMatrix N (complexDerivative ρ hρ Z) = dC (repMatrix ρ) (toMatrix N Z) := by
  obtain ⟨A, hA, B, hB, hZ, hD⟩ :=
    TheoryLayer.Proofs.Logic.the_spec (TheoryLayer.LieAlgebra.Claims3.complexDerivativeExistsUnique N I J ρ hρ Z)
  show toMatrix N (TheoryLayer.Logic.the _) = _
  rw [hD, toMatrix_add, toMatrix_smul, complexHom_imag, toMatrix_derivative, toMatrix_derivative, hZ, toMatrix_add,
    toMatrix_smul, complexHom_imag, dC_eq ((lieAlgebra_unitary_iff A).1 hA) ((lieAlgebra_unitary_iff B).1 hB)]

omit [DecidableEq I] in
theorem toMatrix_bracket (A B : I → I → N.C) :
    toMatrix N (bracket A B) = toMatrix N A * toMatrix N B - toMatrix N B * toMatrix N A := by
  unfold bracket
  rw [toMatrix_add, toMatrix_neg, toMatrix_product, toMatrix_product, sub_eq_add_neg]

end Representation

theorem complexDerivativeExtends [TheoryLayer.LieAlgebra.Claims3] : TheoryLayer.LieAlgebra.ComplexDerivativeExtends := by
  intro N I _ J _ ρ hρ X hX
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  have := finite_of_finite J
  let := Fintype.ofFinite J
  apply toMatrix_injective N
  rw [toMatrix_complexDerivative, toMatrix_derivative,
    dC_of_skew (isContRep_repMatrix ρ hρ) ((lieAlgebra_unitary_iff X).1 hX)]

theorem complexDerivativeLinear [TheoryLayer.LieAlgebra.Claims3] : TheoryLayer.LieAlgebra.ComplexDerivativeLinear := by
  intro N I _ J _ ρ hρ
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  have := finite_of_finite J
  let := Fintype.ofFinite J
  refine ⟨fun Z W => ?_, fun c Z => ?_⟩
  · apply toMatrix_injective N
    rw [toMatrix_complexDerivative, toMatrix_add, toMatrix_add, toMatrix_complexDerivative,
      toMatrix_complexDerivative, dC_add (isContRep_repMatrix ρ hρ)]
  · apply toMatrix_injective N
    rw [toMatrix_complexDerivative, toMatrix_smul, toMatrix_smul, toMatrix_complexDerivative,
      dC_smul (isContRep_repMatrix ρ hρ)]

theorem complexDerivativeBracket [TheoryLayer.LieAlgebra.Claims3] :
    TheoryLayer.LieAlgebra.ComplexDerivativeBracket := by
  intro N I _ J _ ρ hρ Z W
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  have := finite_of_finite J
  let := Fintype.ofFinite J
  apply toMatrix_injective N
  rw [toMatrix_complexDerivative, toMatrix_bracket, toMatrix_bracket, toMatrix_complexDerivative,
    toMatrix_complexDerivative, dC_bracket (isContRep_repMatrix ρ hρ)]

/-- **The claims of the book `TheoryLayer.Books.LieAlgebra`**, under its assumption (the claims of the book
`Representations`). -/
theorem claims : TheoryLayer.LieAlgebra.Claims where
  claims3 := assumeClaims3
  complexDerivativeExtends := complexDerivativeExtends
  complexDerivativeLinear := complexDerivativeLinear
  complexDerivativeBracket := complexDerivativeBracket

end TheoryLayer.Proofs.LieAlgebra
