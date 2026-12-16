import TheoryLayer.Books.LieAlgebra
import TheoryLayer.Books.Calculus

/-!
# Book: functions on groups of matrices

This book builds on the earlier books and imports nothing else. **It assumes the claims of the books `LieAlgebra` and `Calculus`**
(the exponential of matrices, and with it the claims of `Representations` and `UnitaryGroup`).

A group of matrices `G` is a set of complex square matrices containing the identity matrix and closed under products
and inverses. The book is about functions `f` on `G` with values in a space of vectors `ℂᴶ`.

* **Right derivatives.** For `X` in the Lie algebra of `G`, the right derivative of `f` at `g` in the direction `X` is
  the derivative at `0` of `t ↦ f(g exp(t X))`.
* **Smooth functions.** A function is of class `C⁰` if it is continuous, and of class `Cᵏ⁺¹` if all its right
  derivatives exist and are of class `Cᵏ`. It is smooth if it is of class `Cᵏ` for every `k`.
* **Complexified right derivatives.** If every complex matrix `Z` is `A + i B` with `A`, `B` in the Lie algebra, in
  exactly one way (`G` is a *real form*), the right derivative at `Z` is `R_A f + i R_B f`.
* **Haar integrals.** A Haar integral on `G` assigns to every continuous real function with compact support a real
  number, linearly, positively and invariantly under left translation, and not always `0`.
* **Square-integrable functions.** `f` is square integrable if the Haar integrals of the continuous functions with
  compact support lying between `0` and `|f_j|²` are bounded, for every coordinate `j`. No integral of a function
  which is not integrable is ever formed.
* **Integrals.** A continuous complex function `u` has integral `z` if it can be approximated by test functions:
  for every `ε > 0` there is a test function at distance at most `ε` from `u` (in the sense of the integral of the
  absolute value) whose integral is at distance at most `ε` from `z`.

The claims: for a smooth function on a closed group of matrices which is a real form, the complexified right
derivative exists and is unique; on a closed group of matrices a Haar integral exists, and any two Haar integrals are
positive multiples of each other; and a function has at most one integral. (For a group which is not
closed, the Lie algebra is still a vector space, but that is Yamabe's theorem; the closed groups are the ones needed
here.)
-/

namespace TheoryLayer.FunctionsOnGroups

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Topology
open TheoryLayer.UnitaryGroup
open TheoryLayer.LieAlgebra

/-! **The assumption of this book**: the claims of the book `LieAlgebra` hold. -/
section

variable [LieAlgebra.Claims]

section

variable {N : NumberSystem} {I : Type} [Finite I] {J : Type}

/-! ## Groups of matrices -/

/-- **`G` is a group of matrices**: it contains the identity matrix, and it is closed under products and inverses. -/
structure IsMatrixGroup (G : Subset (Matrix N.C I I)) : Prop where
  one_mem : identity I ∈ G
  mul_mem : ∀ g h, g ∈ G → h ∈ G → product g h ∈ G
  inv_mem : ∀ g, g ∈ G → ∃ h, h ∈ G ∧ product g h = identity I ∧ product h g = identity I

variable (N I) in
/-- The zero matrix. -/
noncomputable def zeroMatrix : Matrix N.C I I := fun _ _ => 0

/-- **`G` is a real form**: every complex matrix is `A + i B` with `A`, `B` in the Lie algebra of `G`, and in exactly
one way: `A + i B = 0` for `A`, `B` in the Lie algebra only if `A = B = 0`. -/
noncomputable def IsRealForm (G : Subset (Matrix N.C I I)) : Prop :=
  (∀ Z : Matrix N.C I I, ∃ A B, A ∈ lieAlgebra G ∧ B ∈ lieAlgebra G ∧ Z = add A (smul (imag N) B)) ∧
    ∀ A B, A ∈ lieAlgebra G → B ∈ lieAlgebra G → add A (smul (imag N) B) = zeroMatrix N I →
      A = zeroMatrix N I ∧ B = zeroMatrix N I

/-- **`G` is closed** in the space of complex matrices. -/
noncomputable def IsClosedSet (G : Subset (Matrix N.C I I)) : Prop :=
  let _ := matrixSpace N I
  IsClosed G

/-- **The space `G`**, with the topology of a subset of the space of complex matrices. -/
noncomputable abbrev groupSpace (G : Subset (Matrix N.C I I)) : TopologicalSpace (Elem G) :=
  let _ := matrixSpace N I
  subsetSpace G

/-- `g exp(t X)`, as an element of `G`. -/
noncomputable def rightMove {G : Subset (Matrix N.C I I)} (hG : IsMatrixGroup G) (g : Elem G) (X : Matrix N.C I I)
    (hX : X ∈ lieAlgebra G) (t : N.R) : Elem G :=
  ⟨product g.val (exp X t), hG.mul_mem _ _ g.mem (hX t)⟩

/-! ## Right derivatives -/

/-- **The curve `c` of vectors has derivative `d` at `0`**: for every `ε > 0` there is `δ > 0` such that, for every
real number `t` with `t² < δ`, every coordinate of `c(t) − c(0) − t d` has absolute value squared at most `ε t²`. -/
noncomputable def HasVectorDerivativeAtZero (c : N.R → Vec N.C J) (d : Vec N.C J) : Prop :=
  ∀ ε : N.R, 0 < ε → ∃ δ : N.R, 0 < δ ∧ ∀ t : N.R, t * t < δ → ∀ a,
    Complex.normSq (c t a - c 0 a - Complex.ofReal t * d a) ≤ ε * (t * t)

variable {G : Subset (Matrix N.C I I)} (hG : IsMatrixGroup G)

/-- **`f'` is the right derivative of `f` in the direction `X`**: at every `g`, the curve `t ↦ f(g exp(t X))` has
derivative `f'(g)` at `0`. -/
noncomputable def IsRightDerivative (f : Elem G → Vec N.C J) (X : Matrix N.C I I) (hX : X ∈ lieAlgebra G)
    (f' : Elem G → Vec N.C J) : Prop :=
  ∀ g, HasVectorDerivativeAtZero (fun t => f (rightMove hG g X hX t)) (f' g)

/-! ## Smooth functions -/

variable (N) in
/-- **The function `f` on `G` is continuous**, for the topology of `G` and that of `ℂᴶ`. -/
noncomputable def IsContinuousFunction (f : Elem G → Vec N.C J) : Prop :=
  let _ := groupSpace G
  let _ := complexSpace N
  let _ := functionSpace J N.C
  Continuous f

/-- `C k` is the collection of functions of class `Cᵏ` on `G`, for every integer `k ≥ 0`: `C 0` consists of the
continuous functions, and `f` is in `C (k + 1)` if and only if for every `X` in the Lie algebra the right derivative
of `f` in the direction `X` exists and is in `C k`. -/
noncomputable def IsClasses (C : N.Z → Subset (Elem G → Vec N.C J)) : Prop :=
  (∀ f, f ∈ C 0 ↔ IsContinuousFunction N f) ∧
    ∀ k : N.Z, 0 ≤ k → ∀ f, f ∈ C (k + 1) ↔
      ∀ (X : Matrix N.C I I) (hX : X ∈ lieAlgebra G), ∃ f', IsRightDerivative hG f X hX f' ∧ f' ∈ C k

/-- **`f` is smooth**: it is of class `Cᵏ` for every integer `k ≥ 0`. -/
noncomputable def IsSmooth (f : Elem G → Vec N.C J) : Prop :=
  ∀ k : N.Z, 0 ≤ k → ∃ C, IsClasses hG C ∧ f ∈ C k

/-- **`F` is the right derivative of `f` at the complex matrix `Z`**: `Z = A + i B` with `A`, `B` in the Lie algebra,
and `F = R_A f + i R_B f`. -/
noncomputable def IsComplexRightDerivative (f : Elem G → Vec N.C J) (Z : Matrix N.C I I)
    (F : Elem G → Vec N.C J) : Prop :=
  ∃ (A : Matrix N.C I I) (hA : A ∈ lieAlgebra G) (B : Matrix N.C I I) (hB : B ∈ lieAlgebra G)
    (FA FB : Elem G → Vec N.C J), Z = add A (smul (imag N) B) ∧
    IsRightDerivative hG f A hA FA ∧ IsRightDerivative hG f B hB FB ∧ F = fun g a => FA g a + imag N * FB g a

/-! ## Haar integrals and square-integrable functions -/

variable (N) in
/-- **`φ` is a test function**: a continuous real function on `G` which vanishes outside a compact subset. -/
noncomputable def IsTestFunction (φ : Elem G → N.R) : Prop :=
  (let _ := groupSpace G
   let _ := realSpace N
   Continuous φ) ∧
  ∃ S : Subset (Elem G), (let _ := groupSpace G
                          let _ := subsetSpace S
                          IsCompact (Elem S)) ∧ ∀ g, ¬ g ∈ S → φ g = 0

variable (N G) in
/-- The test functions on `G`. -/
noncomputable abbrev TestFunction : Type := Elem (fun φ : Elem G → N.R => IsTestFunction N φ)

/-- **`H` is a Haar integral on `G`**: it assigns a real number to every test function; it is additive and
commutes with multiplication by real numbers; it is positive (non-negative on non-negative functions); it is
invariant under left translation by every element of `G`; and it is not always `0`. -/
structure IsHaarIntegral (H : TestFunction N G → N.R) : Prop where
  add : ∀ φ ψ χ : TestFunction N G, (∀ g, χ.val g = φ.val g + ψ.val g) → H χ = H φ + H ψ
  smul : ∀ (c : N.R) (φ χ : TestFunction N G), (∀ g, χ.val g = c * φ.val g) → H χ = c * H φ
  positive : ∀ φ : TestFunction N G, (∀ g, 0 ≤ φ.val g) → 0 ≤ H φ
  leftInvariant : ∀ (h : Elem G) (φ χ : TestFunction N G),
    (∀ g (hg : product h.val g.val ∈ G), χ.val g = φ.val ⟨product h.val g.val, hg⟩) → H χ = H φ
  nonzero : ∃ φ : TestFunction N G, ¬ H φ = 0

/-- **`f` is square integrable**: it is continuous, and there is a Haar integral `H` such that for every coordinate
`j` the integrals `H φ` of the test functions `φ` with `0 ≤ φ ≤ |f_j|²` are bounded above. Since any two Haar
integrals differ by a positive factor (the claim `HaarIntegralUnique`), the choice of `H` does not matter. -/
noncomputable def IsSquareIntegrable (f : Elem G → Vec N.C J) : Prop :=
  IsContinuousFunction N f ∧ ∃ H, IsHaarIntegral H ∧ ∀ j, ∃ M : N.R, ∀ φ : TestFunction N G,
    (∀ g, 0 ≤ φ.val g ∧ φ.val g ≤ Complex.normSq (f g j)) → H φ ≤ M

/-- **`z` is the integral of the continuous complex function `u`** for the Haar integral `H`: `u` is continuous and
is approximated by test functions. For every `ε > 0` there are test functions `φ₁`, `φ₂` such that
`u − (φ₁ + i φ₂)` has integral of its absolute value at most `ε` (every test function `ψ` with
`0 ≤ ψ ≤ |u − (φ₁ + i φ₂)|` has `H ψ ≤ ε`), and `z` differs from `H φ₁ + i H φ₂` by at most `ε`. Continuity matters:
for a function which is not continuous, the test functions below `|u − (φ₁ + i φ₂)|` would only measure a lower
integral. -/
noncomputable def IsIntegral (H : TestFunction N G → N.R) (u : Elem G → N.C) (z : N.C) : Prop :=
  (let _ := groupSpace G
   let _ := complexSpace N
   Continuous u) ∧
  ∀ ε : N.R, 0 < ε → ∃ φ₁ φ₂ : TestFunction N G,
    (∀ ψ : TestFunction N G,
      (∀ g, 0 ≤ ψ.val g ∧ ψ.val g * ψ.val g ≤ Complex.normSq (u g - ⟨φ₁.val g, φ₂.val g⟩)) → H ψ ≤ ε) ∧
    Complex.normSq (z - ⟨H φ₁, H φ₂⟩) ≤ ε * ε

end

/-! ## Claims -/

/-- **The complexified right derivative of a smooth function on a closed real form** exists and is unique. -/
noncomputable def ComplexRightDerivativeExistsUnique : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (J : Type) (G : Subset (Matrix N.C I I)) (hG : IsMatrixGroup G),
    IsClosedSet G → IsRealForm G → ∀ f : Elem G → Vec N.C J, IsSmooth hG f → ∀ Z : Matrix N.C I I,
      ∃! F, IsComplexRightDerivative hG f Z F

/-- **A function has at most one integral**, for a given Haar integral on a closed group of matrices. -/
noncomputable def IntegralAtMostOne : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (G : Subset (Matrix N.C I I)), IsMatrixGroup G → IsClosedSet G →
    ∀ (H : TestFunction N G → N.R) (u : Elem G → N.C) (z z' : N.C), IsHaarIntegral H →
      IsIntegral H u z → IsIntegral H u z' → z = z'

/-- **A closed group of matrices has a Haar integral.** -/
noncomputable def HaarIntegralExists : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (G : Subset (Matrix N.C I I)), IsMatrixGroup G → IsClosedSet G →
    ∃ H : TestFunction N G → N.R, IsHaarIntegral H

/-- **A Haar integral is unique up to a factor**: on a closed group of matrices, any two Haar integrals are positive
multiples of each other. -/
noncomputable def HaarIntegralUnique : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (G : Subset (Matrix N.C I I)), IsMatrixGroup G → IsClosedSet G →
    ∀ H H' : TestFunction N G → N.R, IsHaarIntegral H → IsHaarIntegral H' → ∃ c : N.R, 0 < c ∧ ∀ φ, H' φ = c * H φ

end

/-- What this book claims and does not prove. It includes the claims of the books `LieAlgebra` and `Calculus`, which it
assumes. -/
class Claims : Prop extends lieAlgebra : LieAlgebra.Claims, calculus : Calculus.Claims where
  complexRightDerivativeExistsUnique : ComplexRightDerivativeExistsUnique
  haarIntegralExists : HaarIntegralExists
  haarIntegralUnique : HaarIntegralUnique
  integralAtMostOne : IntegralAtMostOne

/-! ## The complexified right derivative

From here on the claims of this book are assumed. -/

/-- **The right derivative `R_Z f`** of a smooth function `f` on a closed real form `G`, at a complex matrix `Z`:
the `F` with `IsComplexRightDerivative hG f Z F`. -/
noncomputable def complexRightDerivative [claims : Claims] {N : NumberSystem} {I : Type} [Finite I] {J : Type}
    {G : Subset (Matrix N.C I I)} (hG : IsMatrixGroup G) (hc : IsClosedSet G) (hR : IsRealForm G)
    (f : Elem G → Vec N.C J) (hf : IsSmooth hG f) (Z : Matrix N.C I I) : Elem G → Vec N.C J :=
  the (claims.complexRightDerivativeExistsUnique N I J G hG hc hR f hf Z)

end TheoryLayer.FunctionsOnGroups
