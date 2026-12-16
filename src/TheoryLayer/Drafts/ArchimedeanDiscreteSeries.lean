import TheoryLayer.Drafts.DiscreteSeries
import TheoryLayer.Books.FunctionsOnPowers

/-!
# Book: the discrete series of a power of `U(p,q)`

This book builds on the earlier books and imports nothing else. **It assumes the first claims of the book
`DiscreteSeries` and the claims of the book `FunctionsOnPowers`.**

Let `V` be a finite set, the **places**, and `p, q ≥ 1`. The group of this book is the power `G = U(p,q)^V`: the
families `g = (g_v)` of elements of `U(p,q)`, one at each place, with the same signature `(p, q)` everywhere.

* **The data at each place** `v`: dominant weights `a_v` of `U(p)` and `b_v` of `U(q)`, and irreducible
  representations `A_v`, `B_v` with these highest weights, as in the book `DiscreteSeries`.
* **The fibre** is the tensor product over the places of the spaces `A_v ⊗ B_v`. Its coordinates are indexed by the
  families `x = (x_v)`, where `x_v` indexes a coordinate of `A_v ⊗ B_v`.
* **Slices.** Fix a function `f : G → fibre`, a point `g`, a place `v` and a family `y` of coordinates. The slice of
  `f` at `(g, v, y)` is the function on `U(p,q)` with values in `A_v ⊗ B_v` obtained by letting only the entry `g_v`
  vary and only the coordinate at `v` vary: `s(h)_x = f(g')_{x'}`, where `g'` is `g` with `g_v` replaced by `h` and
  `x'` is `y` with `y_v` replaced by `x`.
* **A function of archimedean type** `(a, b, A, B)` is a function `f : G → fibre` which is smooth on `G`, and all of
  whose slices are covariant and satisfy the equations of the book `DiscreteSeries`, at their place. So **the
  differential equations are those of `DiscreteSeries`, in each direction separately**; likewise the covariance under
  `K^V = (U(p) × U(q))^V`, which acts in each place separately.
* **A solution** is a function of archimedean type which is moreover square integrable on `G`. Square integrability
  is kept apart because the archimedean part of an automorphic form (the book `AutomorphicForms`) is of archimedean
  type but not square integrable on `G`: it is periodic under an arithmetic group.

The claims: for the large gap `16 n²` at every place there is a non-zero solution; the solutions form a vector space,
on which `G` acts by left translation. **Existence for the smallest gap, `2`, at every place is a conjecture.**
-/

namespace TheoryLayer.ArchimedeanDiscreteSeries

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.LinearAlgebra
open TheoryLayer.Representations
open TheoryLayer.HighestWeight
open TheoryLayer.FunctionsOnGroups
open TheoryLayer.FunctionsOnPowers
open TheoryLayer.DiscreteSeries

/-! **The assumptions of this book**: the first claims of the book `DiscreteSeries` and the claims of the book
`FunctionsOnPowers` hold. -/
section

variable [sets : Sets.Claims] [DiscreteSeries.Claims1] [FunctionsOnPowers.Claims]

/-- The families `(x_v)` with `x_v` in a finite set `I v`, for `v` in a finite set, form a finite set. -/
noncomputable instance {V : Type} {I : V → Type} [fV : Finite V] [fI : ∀ v, Finite (I v)] : Finite ((v : V) → I v) :=
  ⟨sets.piFinite V I fV.isFinite (fun v => (fI v).isFinite)⟩

section

variable {N : NumberSystem} {p q : N.Z} [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))]
  {V : Type} [Finite V] {JA JB : V → Type} [∀ v, Finite (JA v)] [∀ v, Finite (JB v)]

/-! ## The fibre and the slices -/

variable (JA JB) in
/-- **The coordinates of the fibre** `⊗_v (A_v ⊗ B_v)`: the families `x = (x_v)`, where `x_v` is a coordinate of
`A_v ⊗ B_v`. -/
noncomputable abbrev Fibre : Type := (v : V) → Pair (JA v) (JB v)

/-- **`s` is the slice of `f` at `(g, v, y)`**: `s(h)_x = f(g')_{x'}` whenever `g'` is `g` with the entry at `v`
replaced by `h`, and `x'` is `y` with the entry at `v` replaced by `x`. -/
noncomputable def IsSlice (f : Power V (unitaryPQ N p q) → Vec N.C (Fibre JA JB)) (g : Power V (unitaryPQ N p q))
    (v : V)
    (y : Fibre JA JB) (s : Elem (unitaryPQ N p q) → Vec N.C (Pair (JA v) (JB v))) : Prop :=
  ∀ (h : Elem (unitaryPQ N p q)) (g' : Power V (unitaryPQ N p q)) (x : Pair (JA v) (JB v)) (x' : Fibre JA JB),
    g' v = h → (∀ w, ¬ w = v → g' w = g w) → x' v = x → (∀ w, ¬ w = v → x' w = y w) → s h x = f g' x'

variable (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
  (hR : IsRealForm (unitaryPQ N p q))

/-! ## Functions of archimedean type, and solutions -/

/-- **`f` is of archimedean type `(a, b, A, B)`**: `f : U(p,q)^V → ⊗_v (A_v ⊗ B_v)` is smooth, and every slice of
`f`, at a place `v`, is covariant for `A_v` and `B_v`, smooth, and satisfies the equations of the book
`DiscreteSeries` for `a_v`, `b_v`, `A_v` and `B_v`.

Square integrability on `U(p,q)^V` is not required here (a solution is a square-integrable function of archimedean
type). This is the condition on the archimedean part of an automorphic form: for an automorphic form `φ` and a
finite adele `g_f`, the function `g_∞ ↦ φ(g_∞ g_f)` is invariant under left translation by an arithmetic group `Γ`,
an infinite discrete subgroup of `U(p,q)^V`. Such a function is periodic, so it is not square integrable on
`U(p,q)^V` unless it is `0`. (For the bounded forms of the book `AutomorphicForms` it is square integrable on the
quotient `Γ \ U(p,q)^V` instead, which has finite volume.) -/
noncomputable def IsArchimedeanType (a : V → Weight N p) (b : V → Weight N q)
    (A : (v : V) → Un N p → Matrix N.C (JA v) (JA v))
    (B : (v : V) → Un N q → Matrix N.C (JB v) (JB v)) (f : Power V (unitaryPQ N p q) → Vec N.C (Fibre JA JB)) :
    Prop :=
  IsSmoothOnPower hG f ∧
    ∀ (v : V) (g : Power V (unitaryPQ N p q)) (y : Fibre JA JB)
      (s : Elem (unitaryPQ N p q) → Vec N.C (Pair (JA v) (JB v))),
      IsSlice f g v y s → IsCovariant (A v) (B v) s ∧
        ∃ hs : IsSmooth hG s, SatisfiesEquations hG hc hR (a v) (b v) (A v) (B v) s hs

/-- **`f` is a solution**: `f : U(p,q)^V → ⊗_v (A_v ⊗ B_v)` is of archimedean type `(a, b, A, B)` (it is smooth, and
every slice of `f`, at a place `v`, is covariant for `A_v` and `B_v`, smooth, and satisfies the equations of the book
`DiscreteSeries` for `a_v`, `b_v`, `A_v` and `B_v`), and it is square integrable on `U(p,q)^V`. -/
noncomputable def IsArchimedeanSolution (a : V → Weight N p) (b : V → Weight N q)
    (A : (v : V) → Un N p → Matrix N.C (JA v) (JA v))
    (B : (v : V) → Un N q → Matrix N.C (JB v) (JB v)) (f : Power V (unitaryPQ N p q) → Vec N.C (Fibre JA JB)) :
    Prop :=
  IsArchimedeanType hG hc hR a b A B f ∧ IsSquareIntegrableOnPower f

end

/-! ## Existence, for a given gap -/

/-- **Existence for gap `g`.** Let `p, q ≥ 1`, let `V` be a finite set, and at every place `v` let `a_v`, `b_v` be
dominant weights satisfying the gap condition with gap `g p q`, and `A_v`, `B_v` irreducible representations of `U(p)`
and `U(q)` with highest weights `a_v` and `b_v`. Then there is a non-zero solution on `U(p,q)^V`. -/
noncomputable def ExistsAtInfinityForGap (gap : ∀ N : NumberSystem, N.Z → N.Z → N.Z) : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))]
    (V : Type) [Finite V], 0 < p → 0 < q →
    ∀ (a : V → Weight N p) (b : V → Weight N q), (∀ v, IsDominant (a v) ∧ IsDominant (b v)) →
    (∀ v, HasGap (gap N p q) (a v) (b v)) →
    ∀ (JA JB : V → Type) [∀ v, Finite (JA v)] [∀ v, Finite (JB v)] (A : (v : V) → Un N p → Matrix N.C (JA v) (JA v))
      (B : (v : V) → Un N q → Matrix N.C (JB v) (JB v)) (hA : ∀ v, IsRepresentationOfUn (A v))
      (hB : ∀ v, IsRepresentationOfUn (B v)),
      (∀ v, IsIrreducible N (A v) ∧ HasHighestWeight (A v) (hA v) (a v)) →
      (∀ v, IsIrreducible N (B v) ∧ HasHighestWeight (B v) (hB v) (b v)) →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)),
      ∃ f : Power V (unitaryPQ N p q) → Vec N.C (Fibre JA JB),
        ¬ f = (fun _ => zero N) ∧ IsArchimedeanSolution hG hc hR a b A B f

/-- **Existence for the large gap** `16 n²` at every place. -/
noncomputable def ExistsAtInfinityForLargeGap : Prop := ExistsAtInfinityForGap largeGap

/-! ## The solutions form a representation -/

/-- **The solutions form a vector space**: `0` is a solution, and so are the sum of two solutions and a complex
multiple of a solution. -/
noncomputable def ArchimedeanSolutionsSubspace : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))]
    (V : Type) [Finite V] (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
    (hR : IsRealForm (unitaryPQ N p q)) (a : V → Weight N p) (b : V → Weight N q) (JA JB : V → Type)
    [∀ v, Finite (JA v)] [∀ v, Finite (JB v)] (A : (v : V) → Un N p → Matrix N.C (JA v) (JA v))
    (B : (v : V) → Un N q → Matrix N.C (JB v) (JB v)),
    IsArchimedeanSolution hG hc hR a b A B (fun _ => zero N) ∧
    (∀ f f' f'' : Power V (unitaryPQ N p q) → Vec N.C (Fibre JA JB), (∀ g x, f'' g x = f g x + f' g x) →
      IsArchimedeanSolution hG hc hR a b A B f → IsArchimedeanSolution hG hc hR a b A B f' →
      IsArchimedeanSolution hG hc hR a b A B f'') ∧
    ∀ (c : N.C) (f f' : Power V (unitaryPQ N p q) → Vec N.C (Fibre JA JB)), (∀ g x, f' g x = c * f g x) →
      IsArchimedeanSolution hG hc hR a b A B f → IsArchimedeanSolution hG hc hR a b A B f'

/-- **Left translates of solutions are solutions**: if `f` is a solution and `h` is in `U(p,q)^V`, then `g ↦ f(h g)`
is a solution, the product `h g` being taken in each place. -/
noncomputable def ArchimedeanSolutionsLeftInvariant : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))]
    (V : Type) [Finite V] (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
    (hR : IsRealForm (unitaryPQ N p q)) (a : V → Weight N p) (b : V → Weight N q) (JA JB : V → Type)
    [∀ v, Finite (JA v)] [∀ v, Finite (JB v)] (A : (v : V) → Un N p → Matrix N.C (JA v) (JA v))
    (B : (v : V) → Un N q → Matrix N.C (JB v) (JB v)) (h : Power V (unitaryPQ N p q))
    (f f' : Power V (unitaryPQ N p q) → Vec N.C (Fibre JA JB)),
    (∀ g g' : Power V (unitaryPQ N p q), (∀ v, (g' v).val = product (h v).val (g v).val) → f' g = f g') →
    IsArchimedeanSolution hG hc hR a b A B f → IsArchimedeanSolution hG hc hR a b A B f'

/-! ## Conjectures -/

/-- **Existence for every discrete series at every place**: `ExistsAtInfinityForGap` with the smallest gap, `2`. -/
noncomputable def ExistsAtInfinityForEveryDiscreteSeries : Prop := ExistsAtInfinityForGap smallestGap

end

/-- What this book claims and does not prove: existence for the large gap at every place, and that the solutions form a
vector space invariant under left translation. It includes the claims of the books it assumes. -/
class Claims : Prop extends discreteSeries : DiscreteSeries.Claims, functionsOnPowers : FunctionsOnPowers.Claims where
  existsAtInfinityForLargeGap : ExistsAtInfinityForLargeGap
  archimedeanSolutionsSubspace : ArchimedeanSolutionsSubspace
  archimedeanSolutionsLeftInvariant : ArchimedeanSolutionsLeftInvariant

/-- What this book conjectures: existence for the smallest gap at every place. -/
structure Conjectures [Sets.Claims] [DiscreteSeries.Claims1] [FunctionsOnPowers.Claims] : Prop where
  existsAtInfinityForEveryDiscreteSeries : ExistsAtInfinityForEveryDiscreteSeries

end TheoryLayer.ArchimedeanDiscreteSeries
