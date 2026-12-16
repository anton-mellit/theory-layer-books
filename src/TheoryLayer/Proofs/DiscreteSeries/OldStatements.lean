import Mathlib
import TheoryLayer.Drafts.DiscreteSeries

/-!
# The statements of the previous version of the book `DiscreteSeries`

Untrusted proof code. The previous version of the book claimed existence of solutions for the gap `16 n²`, and the
kernel (with its uniqueness) and the reproducing formula for square-integrable solutions for the gap `2000 n³`. Its
claims are now different; the old statements are kept here, unchanged, so that
their proofs (`Existence.lean`, `Kernel.lean`, `Rigidity`) stay checked and can serve the new claims.
-/

namespace TheoryLayer.Proofs.DiscreteSeries.Old

open TheoryLayer.Numbers TheoryLayer.Sets TheoryLayer.LinearAlgebra TheoryLayer.UnitaryGroup TheoryLayer.Representations
  TheoryLayer.HighestWeight TheoryLayer.FunctionsOnGroups TheoryLayer.DiscreteSeries

section

variable [TheoryLayer.DiscreteSeries.Claims1]

/-- **Existence for gap `g`.** Let `p, q ≥ 1`, let `a` and `b` be dominant weights of `U(p)` and `U(q)` satisfying the
gap condition with gap `g p q`, and let `A` and `B` be irreducible representations of `U(p)` and `U(q)` with highest
weights `a` and `b`. Then there is a non-zero smooth, square-integrable, covariant function `f : U(p,q) → A ⊗ B`
satisfying the equations. The gap `g p q` is allowed to depend on `p` and `q`. -/
def ExistsForGap (g : ∀ N : NumberSystem, N.Z → N.Z → N.Z) : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] [TheoryLayer.Sets.Finite (Index N (p + q))],
    0 < p → 0 < q →
    ∀ (a : Weight N p) (b : Weight N q), IsDominant a → IsDominant b → HasGap (g N p q) a b →
    ∀ (JA JB : Type) [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → TheoryLayer.LinearAlgebra.Matrix N.C JA JA) (B : Un N q → TheoryLayer.LinearAlgebra.Matrix N.C JB JB)
      (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsIrreducible N A → HasHighestWeight A hA a → IsIrreducible N B → HasHighestWeight B hB b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)),
      ∃ (f : Elem (unitaryPQ N p q) → TheoryLayer.LinearAlgebra.Vec N.C (Pair JA JB)) (hf : IsSmooth hG f),
        ¬ f = (fun _ => zero N) ∧ IsSquareIntegrable f ∧ IsCovariant A B f ∧
          SatisfiesEquations hG hc hR a b A B f hf

/-- **The kernel exists, for gap `g`**: under the assumptions of `ExistsForGap g`, there is a kernel. -/
def KernelExistsForGap (gap : ∀ N : NumberSystem, N.Z → N.Z → N.Z) : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] [TheoryLayer.Sets.Finite (Index N (p + q))],
    0 < p → 0 < q →
    ∀ (a : Weight N p) (b : Weight N q), IsDominant a → IsDominant b → HasGap (gap N p q) a b →
    ∀ (JA JB : Type) [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → TheoryLayer.LinearAlgebra.Matrix N.C JA JA) (B : Un N q → TheoryLayer.LinearAlgebra.Matrix N.C JB JB)
      (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsIrreducible N A → HasHighestWeight A hA a → IsIrreducible N B → HasHighestWeight B hB b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)),
      ∃ F : Elem (unitaryPQ N p q) → TheoryLayer.LinearAlgebra.Matrix N.C (Pair JA JB) (Pair JA JB), IsKernel hG hc hR a b A B F

/-- **The kernel exists and is unique, for gap `g`**: under the assumptions of `ExistsForGap g`, there is exactly one
kernel. Its uniqueness says that the lowest `K`-type occurs once (multiplicity one). -/
def KernelExistsUniqueForGap (gap : ∀ N : NumberSystem, N.Z → N.Z → N.Z) : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] [TheoryLayer.Sets.Finite (Index N (p + q))],
    0 < p → 0 < q →
    ∀ (a : Weight N p) (b : Weight N q), IsDominant a → IsDominant b → HasGap (gap N p q) a b →
    ∀ (JA JB : Type) [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → TheoryLayer.LinearAlgebra.Matrix N.C JA JA) (B : Un N q → TheoryLayer.LinearAlgebra.Matrix N.C JB JB)
      (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsIrreducible N A → HasHighestWeight A hA a → IsIrreducible N B → HasHighestWeight B hB b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)),
      ∃! F : Elem (unitaryPQ N p q) → TheoryLayer.LinearAlgebra.Matrix N.C (Pair JA JB) (Pair JA JB), IsKernel hG hc hR a b A B F

/-- **The reproducing formula, for gap `g`.** Under the assumptions of `ExistsForGap g`, let `F` be the kernel and `H`
a Haar integral. There is a complex number `c` such that every solution `f` satisfies
`∫ F(y⁻¹ x) f(y) dy = c f(x)` for every `x` in `U(p,q)`: for every coordinate `i`, the function
`y ↦ (F(z) f(y))_i`, where `y z = x`, has integral `c f(x)_i`. So every solution is recovered from its values by
the kernel; the solutions are exactly the functions `x ↦ ∫ F(y⁻¹ x) u(y) dy`. -/
def ReproducingFormulaForGap (gap : ∀ N : NumberSystem, N.Z → N.Z → N.Z) : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] [TheoryLayer.Sets.Finite (Index N (p + q))],
    0 < p → 0 < q →
    ∀ (a : Weight N p) (b : Weight N q), IsDominant a → IsDominant b → HasGap (gap N p q) a b →
    ∀ (JA JB : Type) [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → TheoryLayer.LinearAlgebra.Matrix N.C JA JA) (B : Un N q → TheoryLayer.LinearAlgebra.Matrix N.C JB JB)
      (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsIrreducible N A → HasHighestWeight A hA a → IsIrreducible N B → HasHighestWeight B hB b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)) (F : Elem (unitaryPQ N p q) → TheoryLayer.LinearAlgebra.Matrix N.C (Pair JA JB) (Pair JA JB))
        (H : TestFunction N (unitaryPQ N p q) → N.R),
      IsKernel hG hc hR a b A B F → IsHaarIntegral H →
      ∃ c : N.C, ∀ f : Elem (unitaryPQ N p q) → TheoryLayer.LinearAlgebra.Vec N.C (Pair JA JB), IsSolution hG hc hR a b A B f →
        ∀ (x : Elem (unitaryPQ N p q)) (i : Pair JA JB) (u : Elem (unitaryPQ N p q) → N.C),
          (∀ y z : Elem (unitaryPQ N p q), product y.val z.val = x.val → u y = apply (F z) (f y) i) →
          IsIntegral H u (c * f x i)

/-- **Existence for a large gap**: `ExistsForGap` with the gap `16 n²`. -/
def ExistsForLargeGap : Prop := ExistsForGap largeGap

/-- **The kernel exists, for the gap `2000 n³`.** -/
def KernelExists : Prop := KernelExistsForGap reproducingGap

/-- **The kernel is unique, for the gap `2000 n³`** (multiplicity one): `KernelExistsUniqueForGap` with the gap
`2000 n³`. -/
def KernelExistsUnique : Prop := KernelExistsUniqueForGap reproducingGap

/-- **The reproducing formula, for the gap `2000 n³`**: `ReproducingFormulaForGap` with the gap `2000 n³`. -/
def ReproducingFormula : Prop := ReproducingFormulaForGap reproducingGap

end

end TheoryLayer.Proofs.DiscreteSeries.Old
