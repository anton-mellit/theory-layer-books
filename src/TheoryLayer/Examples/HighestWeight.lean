import TheoryLayer.Books.HighestWeight

/-!
# Examples for the book `HighestWeight`

Examples test the statements of a book: they say what its definitions give in special cases, where the answer is
known independently. Like a book, this file contains statements only; the proofs are in
`TheoryLayer/Proofs/Examples/HighestWeight.lean`. **It assumes the claims of the book `LieAlgebra`**, as the book does.

* **The standard representation** `g ↦ g` of `U(n)`, `n ≥ 1`, is an irreducible representation with highest weight
  `(1, 0, …, 0)`.
* **Its dual** `g ↦ ḡ` (complex conjugate entries) is an irreducible representation with highest weight
  `(0, …, 0, −1)`.
* **A non-example.** For `n ≥ 2`, the last basis vector `e_n` of the standard representation is a weight vector, but it
  is not a highest weight vector, of any weight: a raising operator moves it.
-/

namespace TheoryLayer.HighestWeight

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.LinearAlgebra
open TheoryLayer.UnitaryGroup
open TheoryLayer.Representations

section

variable [LieAlgebra.Claims]

/-- **The standard representation.** For `n ≥ 1`, `g ↦ g` is an irreducible representation of `U(n)` on `ℂⁿ` with
highest weight `(1, 0, …, 0)`. -/
noncomputable def StandardRepresentation : Prop :=
  ∀ (N : NumberSystem) (n : N.Z) [Finite (Index N n)], 0 < n →
    ∃ hρ : IsRepresentationOfUn (fun g : Un N n => g.val),
      IsIrreducible N (fun g : Un N n => g.val) ∧
        HasHighestWeight (fun g : Un N n => g.val) hρ (fun i => open Classical in if i.val = 1 then 1 else 0)

/-- **The dual of the standard representation.** For `n ≥ 1`, `g ↦ ḡ` is an irreducible representation of `U(n)` on
`ℂⁿ` with highest weight `(0, …, 0, −1)`. -/
noncomputable def DualStandardRepresentation : Prop :=
  ∀ (N : NumberSystem) (n : N.Z) [Finite (Index N n)], 0 < n →
    ∃ hρ : IsRepresentationOfUn (fun g : Un N n => fun i j => conj (g.val i j)),
      IsIrreducible N (fun g : Un N n => fun i j => conj (g.val i j)) ∧
        HasHighestWeight (fun g : Un N n => fun i j => conj (g.val i j)) hρ
          (fun i => open Classical in if i.val = n then -1 else 0)

/-- **A weight vector which is not a highest weight vector.** For `n ≥ 2`, in the standard representation the last
basis vector `e_n` is a weight vector of weight `(0, …, 0, 1)`, and it is not a highest weight vector of any weight. -/
noncomputable def LastVectorNotHighest : Prop :=
  ∀ (N : NumberSystem) (n : N.Z) [Finite (Index N n)], 1 < n →
    ∀ hρ : IsRepresentationOfUn (fun g : Un N n => g.val),
      let e : Vec N.C (Index N n) := fun i => open Classical in if i.val = n then 1 else 0
      IsWeightVector (fun g : Un N n => g.val) (fun i => open Classical in if i.val = n then 1 else 0) e ∧
        ∀ w, ¬ IsHighestWeightVector (fun g : Un N n => g.val) hρ w e

end

/-- The examples for the book `HighestWeight`. -/
structure Examples [LieAlgebra.Claims] : Prop where
  standardRepresentation : StandardRepresentation
  dualStandardRepresentation : DualStandardRepresentation
  lastVectorNotHighest : LastVectorNotHighest

end TheoryLayer.HighestWeight
