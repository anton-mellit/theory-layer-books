import TheoryLayer.Books.LieAlgebra

/-!
# Book: highest weights for the unitary group

This book builds on the earlier books and imports nothing else. **It assumes the claims of the book `LieAlgebra`**
(and with them those of `Representations` and `UnitaryGroup`).

Here `n` is an integer of a number system `N` for which the set `{1, …, n}` is finite, and `U(n)` is the unitary
group of matrices indexed by `{1, …, n}`.

* **A weight** is a sequence `w 1, …, w n` of integers. It is **dominant** if `w 1 ≥ w 2 ≥ … ≥ w n`.
* **Powers.** `q` is the sequence of powers of a complex number `z` if `q 0 = 1` and `q (k + 1) = q k · z` for every
  integer `k`, positive or negative; then `q k` is `zᵏ`.
* **A weight vector** of weight `m` in a representation `ρ` of `U(n)`: a vector `v` with `ρ(t) v = zᵐⁱ v` for every
  `i` and every unitary matrix `t` which is diagonal with entry `z` at place `i` and `1` at the other places. Such
  matrices generate the torus of diagonal unitary matrices, so this says that the torus acts on `v` through the
  character `diag(z₁, …, zₙ) ↦ z₁ᵐ¹ ⋯ zₙᵐⁿ`.
* **The raising operators** are the matrices `E_{ij}` with `i < j`: entry `1` at the place `(i, j)` and `0`
  elsewhere. They act on a representation `ρ` through its complexified derivative `dρ`, from the book `LieAlgebra`.
* **A highest weight vector** of weight `w`: a non-zero weight vector `v` of weight `w` which is killed by the
  raising operators, `dρ(E_{ij}) v = 0` for all `i < j`.

The claims:

* a non-zero complex number has exactly one sequence of powers;
* **existence**: for every dominant weight `w` there is an irreducible representation of `U(n)` with a highest weight
  vector of weight `w`;
* **uniqueness**: two irreducible representations of `U(n)` with highest weight vectors of the same weight are
  isomorphic;
* in the form "exactly one": for every dominant weight `w` there is exactly one function on `U(n)` which is the
  character of an irreducible representation with a highest weight vector of weight `w`;
* **classification**: in every irreducible representation of `U(n)` there is a highest weight vector; the highest
  weight vectors form, together with `0`, a line; their weight is dominant.
-/

namespace TheoryLayer.HighestWeight

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Groups
open TheoryLayer.Topology
open TheoryLayer.UnitaryGroup
open TheoryLayer.Representations
open TheoryLayer.LieAlgebra

/-! **The assumption of this book**: the claims of the book `LieAlgebra` hold. -/
section

variable [LieAlgebra.Claims]

section

variable (N : NumberSystem) (n : N.Z)

/-! ## Weights -/

/-- The index set `{1, …, n}`. -/
noncomputable abbrev Index : Type := Elem (Interval N 1 n)

/-- **A weight**: an integer `w i` for each index `i` in `{1, …, n}`. -/
noncomputable abbrev Weight : Type := Index N n → N.Z

variable {N n}

/-- **The weight `w` is dominant**: `w 1 ≥ w 2 ≥ … ≥ w n`. -/
noncomputable def IsDominant (w : Weight N n) : Prop := ∀ i j : Index N n, i.val < j.val → w j ≤ w i

/-! ## Powers -/

/-- **`q` is the sequence of powers of `z`**: `q 0 = 1` and `q (k + 1) = q k · z` for every integer `k`. Then `q k`
is `zᵏ`, for positive and for negative `k`. -/
noncomputable def IsPowers (z : N.C) (q : N.Z → N.C) : Prop := q 0 = 1 ∧ ∀ k : N.Z, q (k + 1) = q k * z

/-! ## Weight vectors and highest weight vectors -/

/-- The diagonal matrix with entry `z` at the place `i` and `1` at the other places of the diagonal. -/
noncomputable def diagonalAt (i : Index N n) (z : N.C) : Matrix N.C (Index N n) (Index N n) :=
  fun a b => if a = i ∧ b = i then z else if a = b then 1 else 0

/-- **The matrix `E_{ij}`**: entry `1` at the place `(i, j)` and `0` elsewhere. For `i < j` it is a raising
operator. -/
noncomputable def elementary (i j : Index N n) : Matrix N.C (Index N n) (Index N n) :=
  fun a b => if a = i ∧ b = j then 1 else 0

variable (N n) [Finite (Index N n)] {J J' : Type} [Finite J] [Finite J']

/-- **The unitary group `U(n)`.** -/
noncomputable abbrev Un : Type := U N (Index N n)

variable {N n}

/-- **`ρ` is a representation of `U(n)`** on `ℂᴶ`, for the group structure and the topology of `U(n)` named in the
book `UnitaryGroup`. -/
noncomputable def IsRepresentationOfUn (ρ : Un N n → Matrix N.C J J) : Prop := IsUnitaryRepresentation N (Index N n) ρ

/-- **`v` is a weight vector of weight `m`** in `ρ`: for every index `i`, every complex number `z` and every element
`t` of `U(n)` which is the diagonal matrix with `z` at the place `i` and `1` elsewhere, `ρ(t) v = zᵐⁱ v`. -/
noncomputable def IsWeightVector (ρ : Un N n → Matrix N.C J J) (m : Weight N n) (v : Vec N.C J) : Prop :=
  ∀ (i : Index N n) (z : N.C) (t : Un N n) (q : N.Z → N.C), t.val = diagonalAt i z → IsPowers z q →
    apply (ρ t) v = fun j => q (m i) * v j

/-- **`v` is a highest weight vector of weight `w`** in the representation `ρ`: `v` is a non-zero weight vector of
weight `w`, and it is killed by the raising operators: `dρ(E_{ij}) v = 0` for all `i < j`. -/
noncomputable def IsHighestWeightVector (ρ : Un N n → Matrix N.C J J) (hρ : IsRepresentationOfUn ρ) (w : Weight N n)
    (v : Vec N.C J) : Prop :=
  ¬ v = zero N ∧ IsWeightVector ρ w v ∧
    ∀ i j : Index N n, i.val < j.val → apply (complexDerivative ρ hρ (elementary i j)) v = zero N

/-- **`ρ` has a highest weight vector of weight `w`.** -/
noncomputable def HasHighestWeight (ρ : Un N n → Matrix N.C J J) (hρ : IsRepresentationOfUn ρ)
    (w : Weight N n) : Prop :=
  ∃ v, IsHighestWeightVector ρ hρ w v

end

/-! ## Claims -/

/-- A non-zero complex number has exactly one sequence of powers. -/
noncomputable def PowersExistUnique : Prop :=
  ∀ (N : NumberSystem) (z : N.C), ¬ z = 0 → ∃! q : N.Z → N.C, IsPowers z q

/-- **Existence.** For every dominant weight `w` there is an irreducible representation of `U(n)` with a highest
weight vector of weight `w`. -/
noncomputable def HighestWeightExists : Prop :=
  ∀ (N : NumberSystem) (n : N.Z) [Finite (Index N n)] (w : Weight N n), IsDominant w →
    ∃ (J : Type) (_ : Finite J) (ρ : Un N n → Matrix N.C J J) (hρ : IsRepresentationOfUn ρ),
      IsIrreducible N ρ ∧ HasHighestWeight ρ hρ w

/-- **Uniqueness.** Two irreducible representations of `U(n)` with highest weight vectors of the same weight are
isomorphic. -/
noncomputable def HighestWeightUnique : Prop :=
  ∀ (N : NumberSystem) (n : N.Z) [Finite (Index N n)] (J J' : Type) [Finite J] [Finite J']
    (ρ : Un N n → Matrix N.C J J) (ρ' : Un N n → Matrix N.C J' J') (hρ : IsRepresentationOfUn ρ)
    (hρ' : IsRepresentationOfUn ρ') (w : Weight N n),
    IsIrreducible N ρ → HasHighestWeight ρ hρ w → IsIrreducible N ρ' → HasHighestWeight ρ' hρ' w →
    AreIsomorphic N ρ ρ'

/-- **Exactly one character.** For every dominant weight `w` there is exactly one function on `U(n)` which is the
character of an irreducible representation of `U(n)` with a highest weight vector of weight `w`. -/
noncomputable def CharacterExistsUnique : Prop :=
  ∀ (N : NumberSystem) (n : N.Z) [Finite (Index N n)] (w : Weight N n), IsDominant w →
    ∃! χ : Un N n → N.C, ∃ (J : Type) (_ : Finite J) (ρ : Un N n → Matrix N.C J J) (hρ : IsRepresentationOfUn ρ),
      IsIrreducible N ρ ∧ HasHighestWeight ρ hρ w ∧ χ = character N ρ

/-- **Classification.** In an irreducible representation of `U(n)` there is a highest weight vector; any two are
multiples of each other; and their weight is dominant. -/
noncomputable def IrreducibleHasHighestWeight : Prop :=
  ∀ (N : NumberSystem) (n : N.Z) [Finite (Index N n)] (J : Type) [Finite J] (ρ : Un N n → Matrix N.C J J)
    (hρ : IsRepresentationOfUn ρ), IsIrreducible N ρ →
    (∃ w, HasHighestWeight ρ hρ w) ∧
    (∀ w w' v v', IsHighestWeightVector ρ hρ w v → IsHighestWeightVector ρ hρ w' v' →
      ∃ c : N.C, v' = fun j => c * v j) ∧
    ∀ w, HasHighestWeight ρ hρ w → IsDominant w

end

/-- What this book claims and does not prove: the powers, existence, uniqueness, exactly one character, and
classification. It includes the claims of the book `LieAlgebra`, which it assumes. -/
class Claims : Prop extends lieAlgebra : LieAlgebra.Claims where
  powersExistUnique : PowersExistUnique
  highestWeightExists : HighestWeightExists
  highestWeightUnique : HighestWeightUnique
  characterExistsUnique : CharacterExistsUnique
  irreducibleHasHighestWeight : IrreducibleHasHighestWeight

end TheoryLayer.HighestWeight
