import TheoryLayer.Books.LinearAlgebra
import TheoryLayer.Books.Topology
import TheoryLayer.Books.ExpLog

/-!
# Book: calculus

This book builds on the books `Numbers`, `Sets`, `Fields`, `LinearAlgebra`, `Topology`, `ExpLog` and imports nothing
else. **It assumes the claims of the books `Fields`, `Topology` and `ExpLog`** (the exponential function, the
logarithm and real powers, which every book built on this one may use).

The book is about maps `f : U → ℝᴶ` defined on a subset `U` of `ℝᴵ`, where `I` and `J` are finite sets, `ℝ` is the
real numbers of a number system `N`, and `ℝᴵ` is the space of vectors `I → ℝ`.

* **Partial derivatives.** `HasPartialDerivativeAt g i x a` says that the function `g` on `U` has partial derivative
  `a` at `x` in the direction of the coordinate `i`.
* **Functions of class `Cᵏ` and smooth functions.** A function is of class `C⁰` if it is continuous, and of class
  `Cᵏ⁺¹` if all its partial derivatives exist and are of class `Cᵏ`. Here `k ≥ 0` is an integer of the number system.
  A function is smooth if it is of class `Cᵏ` for every `k`. A map into `ℝᴶ` is smooth if its coordinates are.
* **The derivative.** `HasDerivativeAt f x A` says that the matrix `A` is the derivative of the map `f` at `x`:
  `f(y) − f(x) − A (y − x)` is small compared with `y − x`. Sizes of vectors are measured by the largest absolute
  value of a coordinate, so no square roots are needed.

The claims: the derivative is unique; a smooth map has a derivative, whose entries are the partial derivatives;
smooth maps are continuous; linear maps are smooth; compositions of smooth maps are smooth (the chain rule).
-/

namespace TheoryLayer.Calculus

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Topology

/-! **The assumptions of this book**: the claims of the books `Fields` and `Topology` hold. -/
section

variable [fields : Fields.Claims] [Topology.Claims]

/-- The real numbers of a number system are a field. This states a fact about the operations which the real numbers
already have; it chooses nothing. -/
noncomputable instance (N : NumberSystem) : Field N.R := ⟨fields.realsField N.R⟩

section

variable (N : NumberSystem) {I J L : Type} [Finite I] [Finite J] [Finite L]

/-! ## The space `ℝᴵ` -/

variable (I) in
/-- **The space `ℝᴵ`** of vectors `I → ℝ`: the product of copies of the real numbers. -/
noncomputable abbrev vectorSpace : TopologicalSpace (Vec N.R I) :=
  let _ := realSpace N
  functionSpace I N.R

/-- The subset `U` of `ℝᴵ` is open. -/
noncomputable def IsOpenInVectors (U : Subset (Vec N.R I)) : Prop :=
  let _ := vectorSpace N I
  IsOpen U

/-- The function `g` on the subset `U` of `ℝᴵ` is continuous, for the topology of `U` as a subset of `ℝᴵ`. -/
noncomputable def IsContinuousFunction (U : Subset (Vec N.R I)) (g : Elem U → N.R) : Prop :=
  let _ := realSpace N
  let _ := vectorSpace N I
  let _ := subsetSpace U
  Continuous g

/-! ## Partial derivatives and smooth functions -/

/-- **The function `g` has partial derivative `a` at `x` in the direction `i`**: for every `ε > 0` there is `δ > 0`
such that, for every point `y` of `U` which differs from `x` only in the coordinate `i`, with
`|y i − x i| ≤ c` where `0 ≤ c < δ`, one has `|g(y) − g(x) − a (y i − x i)| ≤ ε c`. -/
noncomputable def HasPartialDerivativeAt (U : Subset (Vec N.R I)) (g : Elem U → N.R) (i : I) (x : Elem U)
    (a : N.R) : Prop :=
  ∀ ε : N.R, 0 < ε → ∃ δ : N.R, 0 < δ ∧ ∀ (y : Elem U) (c : N.R), 0 ≤ c → c < δ →
    (∀ j, ¬ j = i → y.val j = x.val j) → (-c ≤ y.val i - x.val i ∧ y.val i - x.val i ≤ c) →
    -(ε * c) ≤ g y - g x - a * (y.val i - x.val i) ∧ g y - g x - a * (y.val i - x.val i) ≤ ε * c

/-- **`g'` is the partial derivative of `g` in the direction `i`**, at every point of `U`. -/
noncomputable def IsPartialDerivative (U : Subset (Vec N.R I)) (g : Elem U → N.R) (i : I) (g' : Elem U → N.R) : Prop :=
  ∀ x, HasPartialDerivativeAt N U g i x (g' x)

/-- `C k` is the collection of functions of class `Cᵏ` on `U`, for every integer `k ≥ 0`: `C 0` consists of the
continuous functions, and `g` is in `C (k + 1)` if and only if every partial derivative of `g` exists and is in
`C k`. -/
noncomputable def IsClasses (U : Subset (Vec N.R I)) (C : N.Z → Subset (Elem U → N.R)) : Prop :=
  (∀ g, g ∈ C 0 ↔ IsContinuousFunction N U g) ∧
    ∀ k : N.Z, 0 ≤ k → ∀ g, g ∈ C (k + 1) ↔ ∀ i, ∃ g', IsPartialDerivative N U g i g' ∧ g' ∈ C k

/-- **The function `g` is of class `Cᵏ`** on the open subset `U`, for an integer `k ≥ 0`. -/
noncomputable def IsOfClass (k : N.Z) (U : Subset (Vec N.R I)) (g : Elem U → N.R) : Prop :=
  0 ≤ k ∧ IsOpenInVectors N U ∧ ∃ C, IsClasses N U C ∧ g ∈ C k

/-- **The function `g` is smooth** on the open subset `U`: it is of class `Cᵏ` for every `k ≥ 0`. -/
noncomputable def IsSmoothFunction (U : Subset (Vec N.R I)) (g : Elem U → N.R) : Prop :=
  IsOpenInVectors N U ∧ ∀ k : N.Z, 0 ≤ k → IsOfClass N k U g

/-- **The map `f` into `ℝᴶ` is smooth** on the open subset `U`: every coordinate `x ↦ f x j` is a smooth function. -/
noncomputable def IsSmooth (U : Subset (Vec N.R I)) (f : Elem U → Vec N.R J) : Prop :=
  IsOpenInVectors N U ∧ ∀ j, IsSmoothFunction N U (fun x => f x j)

/-! ## The derivative -/

variable {N} in
/-- The difference `v − w` of two vectors. -/
noncomputable def sub (v w : Vec N.R I) : Vec N.R I := fun i => v i - w i

variable {N} in
/-- **The vector `v` has size at most `c`**: every coordinate lies between `−c` and `c`. -/
noncomputable def BoundedBy (v : Vec N.R I) (c : N.R) : Prop := ∀ i, -c ≤ v i ∧ v i ≤ c

/-- **The matrix `A` is the derivative of `f` at `x`**, for a map `f` on a subset `U` of `ℝᴵ`: for every `ε > 0`
there is `δ > 0` such that, for every point `y` of `U` with `y − x` of size at most `c`, where `0 ≤ c < δ`, the
vector `f(y) − f(x) − A (y − x)` has size at most `ε c`. -/
noncomputable def HasDerivativeAt (U : Subset (Vec N.R I)) (f : Elem U → Vec N.R J) (x : Elem U)
    (A : Matrix N.R J I) : Prop :=
  ∀ ε : N.R, 0 < ε → ∃ δ : N.R, 0 < δ ∧ ∀ (y : Elem U) (c : N.R), 0 ≤ c → c < δ → BoundedBy (sub y.val x.val) c →
    BoundedBy (sub (sub (f y) (f x)) (apply A (sub y.val x.val))) (ε * c)

/-- **`D` is the derivative of `f`**: at every point `x` of `U`, the matrix `D x` is the derivative of `f` at `x`. -/
noncomputable def IsDerivative (U : Subset (Vec N.R I)) (f : Elem U → Vec N.R J) (D : Elem U → Matrix N.R J I) : Prop :=
  ∀ x, HasDerivativeAt N U f x (D x)

/-! ## Claims -/

/-- The derivative at a point of an open subset is unique. -/
noncomputable def DerivativeUnique : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] (U : Subset (Vec N.R I)) (f : Elem U → Vec N.R J) (x : Elem U)
    (A A' : Matrix N.R J I), IsOpenInVectors N U → HasDerivativeAt N U f x A → HasDerivativeAt N U f x A' → A = A'

/-- A smooth map has a derivative, and the entries of the derivative are the partial derivatives of the
coordinates. -/
noncomputable def SmoothHasDerivative : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] (U : Subset (Vec N.R I)) (f : Elem U → Vec N.R J), IsSmooth N U f →
    ∃ D : Elem U → Matrix N.R J I, IsDerivative N U f D ∧
      ∀ j i, IsPartialDerivative N U (fun x => f x j) i (fun x => D x j i)

/-- A smooth map is continuous, as a map from the subset `U` of `ℝᴵ` to `ℝᴶ`. -/
noncomputable def SmoothContinuous : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] (U : Subset (Vec N.R I)) (f : Elem U → Vec N.R J), IsSmooth N U f →
    let _ := vectorSpace N I
    let _ := subsetSpace U
    let _ := vectorSpace N J
    Continuous f

/-- A linear map is smooth: for a matrix `A`, the map `x ↦ A x` on an open subset is smooth. -/
noncomputable def LinearSmooth : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] (U : Subset (Vec N.R I)) (A : Matrix N.R J I),
    IsOpenInVectors N U → IsSmooth N U (fun x : Elem U => apply A x.val)

/-- The composition of smooth maps is smooth: if `f` is smooth on `U` with values in `V`, and `g` is smooth on `V`,
then `x ↦ g (f x)` is smooth on `U`. -/
noncomputable def CompSmooth : Prop :=
  ∀ (I J L : Type) [Finite I] [Finite J] [Finite L] (U : Subset (Vec N.R I)) (V : Subset (Vec N.R J))
    (f : Elem U → Vec N.R J) (g : Elem V → Vec N.R L) (h : ∀ x, f x ∈ V),
    IsSmooth N U f → IsSmooth N V g → IsSmooth N U (fun x => g ⟨f x, h x⟩)

end

end

/-- What this book claims and does not prove. It includes the claims of the books `Fields`, `Topology` and
`ExpLog`, which it assumes. -/
class Claims : Prop extends fields : Fields.Claims, topology : Topology.Claims, expLog : ExpLog.Claims where
  derivativeUnique : ∀ N, DerivativeUnique N
  smoothHasDerivative : ∀ N, SmoothHasDerivative N
  smoothContinuous : ∀ N, SmoothContinuous N
  linearSmooth : ∀ N, LinearSmooth N
  compSmooth : ∀ N, CompSmooth N

end TheoryLayer.Calculus
