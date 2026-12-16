import TheoryLayer.Drafts.DiscreteSeries

/-!
# Examples for the book `DiscreteSeries`: the group `U(1,1)`

Examples test the statements of a book: they say what its definitions give in special cases, where the answer is
known independently. Like a book, this file contains statements only; the proofs are in
`TheoryLayer/Proofs/Examples/DiscreteSeries.lean`. **It assumes the first claims of the book `DiscreteSeries`.**

Here `p = q = 1`. Representations of `U(1)` are given by weights `a = (a₁)` and `b = (b₁)`, and the index set of
`U(1,1)` is `{1, 2}`.

* **The gap condition** says `|a₁ − b₁| ≥ g`: here `x₁ = a₁` and `y₁ = b₁`.
* **The equations** become one first-order equation: for `a₁ > b₁` the right derivative `R₁₂ f` vanishes, and for
  `a₁ < b₁` the right derivative `R₂₁ f` vanishes. So the equations are not empty in rank one. (An earlier definition
  without these equations admitted a cut-off function as a solution.)
* **A non-example: cut-off functions.** If `a₁ ≠ b₁`, a covariant smooth function satisfying the equations which
  vanishes outside a bounded set of matrices is zero. In particular cut-off functions such as
  `g ↦ g₁₁⁻ᵐ χ(Σ |g_rs|²)` with `χ` smooth and of compact support, do not satisfy the equations (unless zero). (For
  `a₁ = b₁` there are no equations; the gap condition excludes this case.)
-/

namespace TheoryLayer.DiscreteSeries

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.LinearAlgebra
open TheoryLayer.Representations
open TheoryLayer.HighestWeight
open TheoryLayer.FunctionsOnGroups

section

variable [TheoryLayer.DiscreteSeries.Claims1]

/-- **The gap condition for `U(1,1)`**: `(a₁ | b₁)` satisfies the gap condition with gap `g` exactly when
`a₁ + g ≤ b₁` or `b₁ + g ≤ a₁`. -/
noncomputable def GapRankOne : Prop :=
  ∀ (N : NumberSystem) [Finite (Index N 1)] [Finite (Index N (1 + 1))] (g : N.Z) (a b : Weight N 1),
    HasGap g a b ↔ ∀ i j, a i + g ≤ b j ∨ b j + g ≤ a i

/-- **The equations for `U(1,1)`.** Let `A` and `B` be irreducible representations of `U(1)` with highest weights
`a = (a₁)` and `b = (b₁)`, and let `f : U(1,1) → A ⊗ B` be smooth. Then `f` satisfies the equations exactly when, at
every point `g`: if `a₁ < b₁`, the right derivative `R₂₁ f(g)` at the matrix `E₂₁` vanishes, and if `a₁ > b₁`, the
right derivative `R₁₂ f(g)` vanishes. -/
noncomputable def EquationsRankOne : Prop :=
  ∀ (N : NumberSystem) [Finite (Index N 1)] [Finite (Index N (1 + 1))]
    (hG : IsMatrixGroup (unitaryPQ N 1 1)) (hc : IsClosedSet (unitaryPQ N 1 1)) (hR : IsRealForm (unitaryPQ N 1 1))
    (a b : Weight N 1) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N 1 → Matrix N.C JA JA)
    (B : Un N 1 → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
    IsIrreducible N A → HasHighestWeight A hA a → IsIrreducible N B → HasHighestWeight B hB b →
    ∀ (f : Elem (unitaryPQ N 1 1) → Vec N.C (Pair JA JB)) (hf : IsSmooth hG f),
      SatisfiesEquations hG hc hR a b A B f hf ↔
        ∀ (g : Elem (unitaryPQ N 1 1)) (i j : Index N 1) (r s : Idx N 1 1), r.val = 1 → s.val = 1 + 1 →
          (a i < b j → complexRightDerivative hG hc hR f hf (elementary s r) g = zero N) ∧
          (b j < a i → complexRightDerivative hG hc hR f hf (elementary r s) g = zero N)

/-- **Cut-off functions are not solutions.** Let `A` and `B` be irreducible representations of `U(1)` with highest
weights `a = (a₁)` and `b = (b₁)`, `a₁ ≠ b₁`, and let `f : U(1,1) → A ⊗ B` be smooth, covariant, and satisfy the
equations. If `f(g) = 0` whenever some entry of `g` has `|g_rs|² > c`, for a real number `c`, then `f = 0`. -/
noncomputable def BoundedSupportRankOne : Prop :=
  ∀ (N : NumberSystem) [Finite (Index N 1)] [Finite (Index N (1 + 1))]
    (hG : IsMatrixGroup (unitaryPQ N 1 1)) (hc : IsClosedSet (unitaryPQ N 1 1)) (hR : IsRealForm (unitaryPQ N 1 1))
    (a b : Weight N 1) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N 1 → Matrix N.C JA JA)
    (B : Un N 1 → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
    IsIrreducible N A → HasHighestWeight A hA a → IsIrreducible N B → HasHighestWeight B hB b →
    (∀ i j, ¬ a i = b j) →
    ∀ (f : Elem (unitaryPQ N 1 1) → Vec N.C (Pair JA JB)) (hf : IsSmooth hG f),
      IsCovariant A B f → SatisfiesEquations hG hc hR a b A B f hf →
      ∀ c : N.R, (∀ (g : Elem (unitaryPQ N 1 1)) (r s : Idx N 1 1), c < Complex.normSq (g.val r s) → f g = zero N) →
        f = fun _ => zero N

end

/-- The examples for the book `DiscreteSeries`. -/
structure Examples [TheoryLayer.DiscreteSeries.Claims1] : Prop where
  gapRankOne : GapRankOne
  equationsRankOne : EquationsRankOne
  boundedSupportRankOne : BoundedSupportRankOne

end TheoryLayer.DiscreteSeries
