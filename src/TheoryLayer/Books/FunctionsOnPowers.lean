import TheoryLayer.Books.FunctionsOnGroups

/-!
# Book: functions on powers of a group of matrices

This book builds on the earlier books and imports nothing else. **It assumes the claims of the book
`FunctionsOnGroups`.**

Let `G` be a group of matrices and `V` a finite set. **The power `G^V`** is the set of families `g = (g_v)` of
elements of `G` indexed by `V`; it is a group, with the product and the inverse taken in each place `v`, and a
space, with the topology of the product of copies of `G`. This book does for functions on `G^V` what the book
`FunctionsOnGroups` does for functions on `G`; the only new point is that **derivatives are taken in each direction
separately**.

* **Partial right derivatives.** For a place `v` and `X` in the Lie algebra of `G`, the right derivative of `f` at `g`
  in the direction `(v, X)` is the derivative at `0` of `t ↦ f(g')`, where `g'` is `g` with the entry `g_v` replaced
  by `g_v exp(t X)`.
* **Smooth functions.** A function is of class `C⁰` if it is continuous, and of class `Cᵏ⁺¹` if all its partial right
  derivatives exist and are of class `Cᵏ`. It is smooth if it is of class `Cᵏ` for every `k`.
* **Haar integrals and square-integrable functions**, as in the book `FunctionsOnGroups`, for the group `G^V`.

The claims: on the power of a closed group of matrices a Haar integral exists, and any two are positive multiples of
each other.
-/

namespace TheoryLayer.FunctionsOnPowers

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Topology
open TheoryLayer.LieAlgebra
open TheoryLayer.FunctionsOnGroups

/-! **The assumption of this book**: the claims of the book `FunctionsOnGroups` hold. -/
section

variable [FunctionsOnGroups.Claims]

section

variable {N : NumberSystem} {I : Type} [Finite I] {J : Type} {V : Type} [Finite V]

/-! ## The power `G^V` -/

variable (V) in
/-- **The power `G^V`**: the families of elements of `G` indexed by `V`. -/
noncomputable abbrev Power (G : Subset (Matrix N.C I I)) : Type := V → Elem G

variable (V) in
/-- **The space `G^V`**, with the topology of the product of copies of `G`. -/
noncomputable abbrev powerSpace (G : Subset (Matrix N.C I I)) : TopologicalSpace (Power V G) :=
  let _ := groupSpace G
  functionSpace V (Elem G)

/-- The family `g` with the entry at the place `v` replaced by `h`. -/
noncomputable def replace {A : Type} (g : V → A) (v : V) (h : A) : V → A := fun w => if w = v then h else g w

variable {G : Subset (Matrix N.C I I)} (hG : IsMatrixGroup G)

/-! ## Partial right derivatives -/

/-- **`f'` is the right derivative of `f` in the direction `(v, X)`**: at every `g`, the curve `t ↦ f(g')`, where
`g'` is `g` with `g_v` replaced by `g_v exp(t X)`, has derivative `f'(g)` at `0`. -/
noncomputable def IsPartialRightDerivative (f : Power V G → Vec N.C J) (v : V) (X : Matrix N.C I I)
    (hX : X ∈ lieAlgebra G)
    (f' : Power V G → Vec N.C J) : Prop :=
  ∀ g, HasVectorDerivativeAtZero (fun t => f (replace g v (rightMove hG (g v) X hX t))) (f' g)

/-! ## Smooth functions -/

variable (N) in
/-- **The function `f` on `G^V` is continuous**, for the topology of `G^V` and that of `ℂᴶ`. -/
noncomputable def IsContinuousOnPower (f : Power V G → Vec N.C J) : Prop :=
  let _ := powerSpace V G
  let _ := complexSpace N
  let _ := functionSpace J N.C
  Continuous f

/-- `C k` is the collection of functions of class `Cᵏ` on `G^V`, for every integer `k ≥ 0`: `C 0` consists of the
continuous functions, and `f` is in `C (k + 1)` if and only if for every place `v` and every `X` in the Lie algebra
the right derivative of `f` in the direction `(v, X)` exists and is in `C k`. -/
noncomputable def IsClassesOnPower (C : N.Z → Subset (Power V G → Vec N.C J)) : Prop :=
  (∀ f, f ∈ C 0 ↔ IsContinuousOnPower N f) ∧
    ∀ k : N.Z, 0 ≤ k → ∀ f, f ∈ C (k + 1) ↔
      ∀ (v : V) (X : Matrix N.C I I) (hX : X ∈ lieAlgebra G),
        ∃ f', IsPartialRightDerivative hG f v X hX f' ∧ f' ∈ C k

/-- **`f` is smooth** on `G^V`: it is of class `Cᵏ` for every integer `k ≥ 0`. -/
noncomputable def IsSmoothOnPower (f : Power V G → Vec N.C J) : Prop :=
  ∀ k : N.Z, 0 ≤ k → ∃ C, IsClassesOnPower hG C ∧ f ∈ C k

/-! ## Haar integrals and square-integrable functions -/

variable (N V G) in
/-- **`φ` is a test function on `G^V`**: a continuous real function which vanishes outside a compact subset. -/
noncomputable def IsTestFunctionOnPower (φ : Power V G → N.R) : Prop :=
  (let _ := powerSpace V G
   let _ := realSpace N
   Continuous φ) ∧
  ∃ S : Subset (Power V G), (let _ := powerSpace V G
                             let _ := subsetSpace S
                             IsCompact (Elem S)) ∧ ∀ g, ¬ g ∈ S → φ g = 0

variable (N V G) in
/-- The test functions on `G^V`. -/
noncomputable abbrev TestFunctionOnPower : Type := Elem (fun φ : Power V G → N.R => IsTestFunctionOnPower N V G φ)

/-- **`H` is a Haar integral on `G^V`**: it assigns a real number to every test function; it is additive and commutes
with multiplication by real numbers; it is positive; it is invariant under left translation by every element `h` of
`G^V` (the product `h g` is taken in each place); and it is not always `0`. -/
structure IsHaarIntegralOnPower (H : TestFunctionOnPower N V G → N.R) : Prop where
  add : ∀ φ ψ χ : TestFunctionOnPower N V G, (∀ g, χ.val g = φ.val g + ψ.val g) → H χ = H φ + H ψ
  smul : ∀ (c : N.R) (φ χ : TestFunctionOnPower N V G), (∀ g, χ.val g = c * φ.val g) → H χ = c * H φ
  positive : ∀ φ : TestFunctionOnPower N V G, (∀ g, 0 ≤ φ.val g) → 0 ≤ H φ
  leftInvariant : ∀ (h : Power V G) (φ χ : TestFunctionOnPower N V G),
    (∀ g g' : Power V G, (∀ v, (g' v).val = product (h v).val (g v).val) → χ.val g = φ.val g') → H χ = H φ
  nonzero : ∃ φ : TestFunctionOnPower N V G, ¬ H φ = 0

/-- **`f` is square integrable on `G^V`**: it is continuous, and there is a Haar integral `H` such that for every
coordinate `j` the integrals `H φ` of the test functions `φ` with `0 ≤ φ ≤ |f_j|²` are bounded above. By the claim
`HaarIntegralOnPowerUnique` the choice of `H` does not matter. -/
noncomputable def IsSquareIntegrableOnPower (f : Power V G → Vec N.C J) : Prop :=
  IsContinuousOnPower N f ∧ ∃ H, IsHaarIntegralOnPower H ∧ ∀ j, ∃ M : N.R, ∀ φ : TestFunctionOnPower N V G,
    (∀ g, 0 ≤ φ.val g ∧ φ.val g ≤ Complex.normSq (f g j)) → H φ ≤ M

end

/-! ## Claims -/

/-- **The power of a closed group of matrices has a Haar integral.** -/
noncomputable def HaarIntegralOnPowerExists : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (V : Type) [Finite V] (G : Subset (Matrix N.C I I)),
    IsMatrixGroup G → IsClosedSet G → ∃ H : TestFunctionOnPower N V G → N.R, IsHaarIntegralOnPower H

/-- **A Haar integral on a power is unique up to a factor**: any two Haar integrals on the power of a closed group of
matrices are positive multiples of each other. -/
noncomputable def HaarIntegralOnPowerUnique : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (V : Type) [Finite V] (G : Subset (Matrix N.C I I)),
    IsMatrixGroup G → IsClosedSet G → ∀ H H' : TestFunctionOnPower N V G → N.R,
      IsHaarIntegralOnPower H → IsHaarIntegralOnPower H' → ∃ c : N.R, 0 < c ∧ ∀ φ, H' φ = c * H φ

end

/-- What this book claims and does not prove: Haar integrals on powers exist and are unique up to a factor. It
includes the claims of the book `FunctionsOnGroups`, which it assumes. -/
class Claims : Prop extends functionsOnGroups : FunctionsOnGroups.Claims where
  haarIntegralOnPowerExists : HaarIntegralOnPowerExists
  haarIntegralOnPowerUnique : HaarIntegralOnPowerUnique

end TheoryLayer.FunctionsOnPowers
