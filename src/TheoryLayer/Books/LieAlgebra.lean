import TheoryLayer.Books.Representations

/-!
# Book: Lie algebras of matrix groups

This book builds on the earlier books and imports nothing else. **It assumes the claims of the book
`Representations`** (and with them those of `UnitaryGroup`). It has three parts.

Matrices are complex square matrices indexed by a finite set, over the complex numbers of a number system `N`; `t`
denotes a real number.

**Part 1: the exponential.** A curve `t ↦ f(t)` of matrices has derivative `D` at `0` if `f(t) − f(0) − t D` is small
compared with `t`. The exponential of a matrix `X` is the one-parameter group `t ↦ exp(t X)`: a curve `γ` with
`γ(0) = 1`, `γ(s + t) = γ(s) γ(t)` and derivative `X` at `0`. The first claim: every matrix has exactly one
exponential.

**Part 2: the Lie algebra, and derivatives of representations.** Assuming the first claim:

* The **Lie algebra** of a set `G` of matrices consists of the matrices `X` with `exp(t X)` in `G` for every `t`. This
  is the usual definition for groups of matrices, and it applies to `U(n)` as well as to `U(p,q)`.
* The **derivative** of a representation `ρ` of `U(I)` in the direction `X` of its Lie algebra is the derivative at
  `0` of the curve `t ↦ ρ(exp(t X))`.

The further claims: the Lie algebra of `U(I)` consists of the matrices `X` with `X* = −X`; and a representation of
`U(I)` has exactly one derivative in each direction of its Lie algebra.

**Part 3: the complexified derivative.** Every complex matrix `Z` is `A + i B` for matrices `A`, `B` in the Lie
algebra of `U(I)`. The derivative of `ρ` at `Z` is `dρ(A) + i dρ(B)`. The third claim: it is well defined, that is,
there is exactly one such matrix. With it the book defines `dρ(Z)` for every complex matrix `Z`; this is how the
raising operators `E_{ij}` act on a representation.

**Part 4: the derivative is a representation of the Lie algebra.** The last claims say that `dρ` extends the
derivative on the Lie algebra of `U(I)`, is complex linear, and respects commutators `[Z, W] = Z W − W Z`. So `dρ` is
a representation of the Lie algebra of all complex matrices. Since the derivative is defined direction by direction,
from the curves `t ↦ ρ(exp(t X))`, these are genuine statements about continuous representations.
-/

namespace TheoryLayer.LieAlgebra

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Groups
open TheoryLayer.Topology
open TheoryLayer.UnitaryGroup
open TheoryLayer.Representations

/-! **The assumption of this book**: the claims of the book `Representations` hold. -/
section

variable [Representations.Claims]

/-! # Part 1: the exponential -/

section

variable {N : NumberSystem} {I : Type}

variable (N) in
/-- The complex number `i`. -/
noncomputable def imag : N.C := ⟨0, 1⟩

/-- The sum `A + B` of two matrices, entry by entry. -/
noncomputable def add (A B : Matrix N.C I I) : Matrix N.C I I := fun a b => A a b + B a b

/-- The multiple `c A` of a matrix by a complex number. -/
noncomputable def smul (c : N.C) (A : Matrix N.C I I) : Matrix N.C I I := fun a b => c * A a b

/-- The negative `−A` of a matrix. -/
noncomputable def neg (A : Matrix N.C I I) : Matrix N.C I I := fun a b => -A a b

/-- The commutator `[A, B] = A B − B A` of two matrices. -/
noncomputable def bracket [Finite I] (A B : Matrix N.C I I) : Matrix N.C I I := add (product A B) (neg (product B A))

/-- **The curve `f` of matrices has derivative `D` at `0`**: for every `ε > 0` there is `δ > 0` such that, for every
real number `t` with `t² < δ`, every entry of `f(t) − f(0) − t D` has absolute value squared at most `ε t²`. -/
noncomputable def HasDerivativeAtZero (f : N.R → Matrix N.C I I) (D : Matrix N.C I I) : Prop :=
  ∀ ε : N.R, 0 < ε → ∃ δ : N.R, 0 < δ ∧ ∀ t : N.R, t * t < δ → ∀ a b,
    Complex.normSq (f t a b - f 0 a b - Complex.ofReal t * D a b) ≤ ε * (t * t)

variable [Finite I]

/-- **`γ` is a one-parameter group** of matrices: `γ(0)` is the identity matrix and `γ(s + t) = γ(s) γ(t)`. -/
noncomputable def IsOneParameterGroup (γ : N.R → Matrix N.C I I) : Prop :=
  γ 0 = identity I ∧ ∀ s t : N.R, γ (s + t) = product (γ s) (γ t)

/-- **`γ` is the exponential of `X`**: a one-parameter group with derivative `X` at `0`. Then `γ(t) = exp(t X)`. -/
noncomputable def IsExponential (X : Matrix N.C I I) (γ : N.R → Matrix N.C I I) : Prop :=
  IsOneParameterGroup γ ∧ HasDerivativeAtZero γ X

end

/-- Every complex square matrix has exactly one exponential. -/
noncomputable def ExponentialExistsUnique : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (X : Matrix N.C I I), ∃! γ, IsExponential X γ

end

/-- **The first claims of this book.** They include the claims of the book `Representations`, which the book
assumes. -/
class Claims1 : Prop extends representations : Representations.Claims where
  exponentialExistsUnique : ExponentialExistsUnique

/-! # Part 2: the Lie algebra, and derivatives of representations

From here on the first claims are assumed. -/

section

variable [claims1 : Claims1]

section

variable {N : NumberSystem} {I : Type} [Finite I]

/-- **The exponential** `t ↦ exp(t X)` of a matrix `X`: the `γ` with `IsExponential X γ`. -/
noncomputable def exp (X : Matrix N.C I I) : N.R → Matrix N.C I I :=
  the (claims1.exponentialExistsUnique N I X)

/-- **The Lie algebra** of a set `G` of matrices: the matrices `X` with `exp(t X)` in `G` for every real `t`. -/
noncomputable def lieAlgebra (G : Subset (Matrix N.C I I)) : Subset (Matrix N.C I I) := fun X => ∀ t : N.R, exp X t ∈ G

variable (N I) in
/-- **`ρ` is a representation of `U(I)`**, for the group structure and the topology of `U(I)` named in the book
`UnitaryGroup`. -/
noncomputable def IsUnitaryRepresentation {J : Type} [Finite J] (ρ : U N I → Matrix N.C J J) : Prop :=
  let _ := unitaryGroup N I
  let _ := unitarySpace N I
  IsRepresentation N ρ

/-- **`D` is the derivative of `ρ` in the direction `X`**, for `X` in the Lie algebra of `U(I)`: the derivative at `0`
of the curve `t ↦ ρ(exp(t X))`. -/
noncomputable def IsDerivativeOf {J : Type} [Finite J] (ρ : U N I → Matrix N.C J J) (X : Matrix N.C I I)
    (hX : X ∈ lieAlgebra (unitary N I)) (D : Matrix N.C J J) : Prop :=
  HasDerivativeAtZero (fun t => ρ ⟨exp X t, hX t⟩) D

end

/-- The Lie algebra of `U(I)` consists of the matrices `X` with `X* = −X`. -/
noncomputable def UnitaryLieAlgebra : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (X : Matrix N.C I I),
    (X ∈ lieAlgebra (unitary N I) → adjoint X = neg X) ∧ (adjoint X = neg X → X ∈ lieAlgebra (unitary N I))

/-- A representation of `U(I)` has exactly one derivative in each direction of the Lie algebra of `U(I)`. -/
noncomputable def DerivativeExistsUnique : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (J : Type) [Finite J] (ρ : U N I → Matrix N.C J J),
    IsUnitaryRepresentation N I ρ →
    ∀ (X : Matrix N.C I I) (hX : X ∈ lieAlgebra (unitary N I)), ∃! D, IsDerivativeOf ρ X hX D

end

/-- **The second claims of this book.** -/
class Claims2 : Prop extends claims1 : Claims1 where
  unitaryLieAlgebra : UnitaryLieAlgebra
  derivativeExistsUnique : DerivativeExistsUnique

/-! # Part 3: the complexified derivative

From here on the second claims are assumed. -/

section

variable [claims2 : Claims2]

section

variable {N : NumberSystem} {I : Type} [Finite I] {J : Type} [Finite J]

/-- **The derivative `dρ(X)`** of a representation `ρ` of `U(I)` in the direction `X` of the Lie algebra of `U(I)`:
the `D` with `IsDerivativeOf ρ X hX D`. -/
noncomputable def derivative (ρ : U N I → Matrix N.C J J) (hρ : IsUnitaryRepresentation N I ρ) (X : Matrix N.C I I)
    (hX : X ∈ lieAlgebra (unitary N I)) : Matrix N.C J J :=
  the (claims2.derivativeExistsUnique N I J ρ hρ X hX)

/-- **`D` is the derivative of `ρ` at the complex matrix `Z`**: `Z = A + i B` with `A`, `B` in the Lie algebra of
`U(I)`, and `D = dρ(A) + i dρ(B)`. -/
noncomputable def IsComplexDerivative (ρ : U N I → Matrix N.C J J) (hρ : IsUnitaryRepresentation N I ρ)
    (Z : Matrix N.C I I)
    (D : Matrix N.C J J) : Prop :=
  ∃ (A : Matrix N.C I I) (hA : A ∈ lieAlgebra (unitary N I)) (B : Matrix N.C I I) (hB : B ∈ lieAlgebra (unitary N I)),
    Z = add A (smul (imag N) B) ∧ D = add (derivative ρ hρ A hA) (smul (imag N) (derivative ρ hρ B hB))

end

/-- The derivative of a representation of `U(I)` at a complex matrix exists and is unique. -/
noncomputable def ComplexDerivativeExistsUnique : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (J : Type) [Finite J] (ρ : U N I → Matrix N.C J J)
    (hρ : IsUnitaryRepresentation N I ρ) (Z : Matrix N.C I I), ∃! D, IsComplexDerivative ρ hρ Z D

end

/-- **The third claims of this book.** -/
class Claims3 : Prop extends claims2 : Claims2 where
  complexDerivativeExistsUnique : ComplexDerivativeExistsUnique

/-! # Part 4: the derivative is a representation of the Lie algebra

From here on the third claims are assumed. -/

section

variable [claims3 : Claims3]

/-- **The derivative `dρ(Z)`** of a representation `ρ` of `U(I)` at a complex matrix `Z`: the `D` with
`IsComplexDerivative ρ hρ Z D`. -/
noncomputable def complexDerivative {N : NumberSystem} {I : Type} [Finite I] {J : Type} [Finite J]
    (ρ : U N I → Matrix N.C J J) (hρ : IsUnitaryRepresentation N I ρ) (Z : Matrix N.C I I) : Matrix N.C J J :=
  the (claims3.complexDerivativeExistsUnique N I J ρ hρ Z)

/-- On the Lie algebra of `U(I)` the complexified derivative is the derivative: `dρ(X)` for `X` with `X* = −X`. -/
noncomputable def ComplexDerivativeExtends : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (J : Type) [Finite J] (ρ : U N I → Matrix N.C J J)
    (hρ : IsUnitaryRepresentation N I ρ) (X : Matrix N.C I I) (hX : X ∈ lieAlgebra (unitary N I)),
    complexDerivative ρ hρ X = derivative ρ hρ X hX

/-- **`dρ` is complex linear**: `dρ(Z + W) = dρ(Z) + dρ(W)` and `dρ(c Z) = c dρ(Z)`. -/
noncomputable def ComplexDerivativeLinear : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (J : Type) [Finite J] (ρ : U N I → Matrix N.C J J)
    (hρ : IsUnitaryRepresentation N I ρ),
    (∀ Z W : Matrix N.C I I, complexDerivative ρ hρ (add Z W) = add (complexDerivative ρ hρ Z) (complexDerivative ρ hρ W)) ∧
    ∀ (c : N.C) (Z : Matrix N.C I I), complexDerivative ρ hρ (smul c Z) = smul c (complexDerivative ρ hρ Z)

/-- **`dρ` respects commutators**: `dρ([Z, W]) = [dρ(Z), dρ(W)]`. -/
noncomputable def ComplexDerivativeBracket : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (J : Type) [Finite J] (ρ : U N I → Matrix N.C J J)
    (hρ : IsUnitaryRepresentation N I ρ) (Z W : Matrix N.C I I),
    complexDerivative ρ hρ (bracket Z W) = bracket (complexDerivative ρ hρ Z) (complexDerivative ρ hρ W)

end

/-- What this book claims and does not prove: the first, second and third claims, and that the complexified
derivative is a representation of the Lie algebra of all complex matrices, extending the derivative. -/
class Claims : Prop extends claims3 : Claims3 where
  complexDerivativeExtends : ComplexDerivativeExtends
  complexDerivativeLinear : ComplexDerivativeLinear
  complexDerivativeBracket : ComplexDerivativeBracket

end TheoryLayer.LieAlgebra
