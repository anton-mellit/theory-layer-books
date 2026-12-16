import TheoryLayer.Books.Numbers

/-!
# Book: sets and maps

This book builds on the book `Numbers` and imports nothing else.

* The sets of this book are the types: a type has elements, functions are defined on types, and a type can be
  finite and have a size.
* A subset of a type `A` is a condition on the elements of `A`. Subsets of the same type can be compared, united and
  intersected.
* An element of a subset `S` is an element `x` of `A` together with the fact `x ∈ S`. These elements form a type,
  `Elem S`. A function on `S` is a function on `Elem S`: it is defined only for arguments satisfying the condition,
  and has no values elsewhere.
* A type has size `n`, for an integer `n ≥ 0` of a number system, if it is in bijection with the integers
  `1, …, n`. A type is finite if it has a size in some number system.

The claims at the end say that compositions of injective (surjective) maps are injective (surjective); that if
`g ∘ f` is injective then so is `f`, and if it is surjective then so is `g`; that a bijection has exactly one inverse;
that a finite type has exactly one size in every number system; that the interval `{m, …, n}` has `n − m + 1`
elements; and that subsets, pairs, unions and finite families of finite types are finite.
-/

namespace TheoryLayer.Sets

/-! ## Subsets -/

/-- **A subset** of `A`: a condition on the elements of `A`. -/
noncomputable abbrev Subset (A : Type) : Type := A → Prop

/-- `x ∈ S`: the element `x` satisfies the condition `S`. -/
scoped notation:50 (priority := high) x:51 " ∈ " S:51 => S x

/-! ## Composition of maps -/

/-- The composition `g ∘ f`: first `f`, then `g`. -/
noncomputable def comp {A B C : Type} (g : B → C) (f : A → B) : A → C := fun x => g (f x)

/-- `g ∘ f` is `comp g f`. -/
scoped infixr:90 (priority := high) " ∘ " => comp

/-! The notation `0`, `1`, `+`, `-`, `*`, `<`, `≤`, `∃!` of the book `Numbers`. It comes after this book's own
notation: once `0` and `1` are redefined, Lean's notation commands, which use numerals internally, no longer work. -/
open TheoryLayer.Logic
open TheoryLayer.Numbers

section

variable {A B : Type}

/-- `S` is included in `T`: every element of `S` is an element of `T`. -/
noncomputable def Included (S T : Subset A) : Prop := ∀ x, x ∈ S → x ∈ T

/-- The whole of `A`, as a subset. -/
noncomputable def univ : Subset A := fun _ => True

/-- The empty subset. -/
noncomputable def empty : Subset A := fun _ => False

/-- `S ∪ {x}`: the subset `S` with the element `x` added. -/
noncomputable def adjoin (x : A) (S : Subset A) : Subset A := fun y => y = x ∨ y ∈ S

/-- The union `S ∪ T`. -/
noncomputable def union (S T : Subset A) : Subset A := fun x => x ∈ S ∨ x ∈ T

/-- The intersection `S ∩ T`. -/
noncomputable def inter (S T : Subset A) : Subset A := fun x => x ∈ S ∧ x ∈ T

/-- The union of a family `F` of subsets: the elements which lie in some member of `F`. -/
noncomputable def unionOf (F : Subset (Subset A)) : Subset A := fun x => ∃ S, S ∈ F ∧ x ∈ S

/-- The complement of `S`. -/
noncomputable def compl (S : Subset A) : Subset A := fun x => ¬ x ∈ S

/-- The image `f(S)`. -/
noncomputable def image (f : A → B) (S : Subset A) : Subset B := fun y => ∃ x, x ∈ S ∧ f x = y

/-- The preimage `f⁻¹(T)`. -/
noncomputable def preimage (f : A → B) (T : Subset B) : Subset A := fun x => f x ∈ T

/-- **An element of the subset `S`**: an element `val` of `A` together with the fact `val ∈ S`. These elements form a
type; a function on `S` is a function on `Elem S`. -/
structure Elem (S : Subset A) where
  val : A
  mem : val ∈ S

/-- **A pair** `(fst, snd)` of an element of `A` and an element of `B`. The pairs form the product of `A` and `B`. -/
structure Pair (A B : Type) where
  fst : A
  snd : B

/-! ## Maps -/

/-- `f` is injective. -/
noncomputable def Injective (f : A → B) : Prop := ∀ x y, f x = f y → x = y

/-- `f` is surjective. -/
noncomputable def Surjective (f : A → B) : Prop := ∀ y, ∃ x, f x = y

/-- **`f` is a bijection.** -/
noncomputable def Bijective (f : A → B) : Prop := Injective f ∧ Surjective f

/-- `g` is inverse to `f`: `g (f x) = x` and `f (g y) = y`. -/
noncomputable def IsInverse (f : A → B) (g : B → A) : Prop := (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y

end

/-! ## Claims on maps -/

/-- The composition of injective maps is injective. -/
noncomputable def CompInjective : Prop :=
  ∀ (A B C : Type) (f : A → B) (g : B → C), Injective f → Injective g → Injective (g ∘ f)

/-- The composition of surjective maps is surjective. -/
noncomputable def CompSurjective : Prop :=
  ∀ (A B C : Type) (f : A → B) (g : B → C), Surjective f → Surjective g → Surjective (g ∘ f)

/-- If `g ∘ f` is injective, then `f` is injective. -/
noncomputable def InjectiveOfComp : Prop :=
  ∀ (A B C : Type) (f : A → B) (g : B → C), Injective (g ∘ f) → Injective f

/-- If `g ∘ f` is surjective, then `g` is surjective. -/
noncomputable def SurjectiveOfComp : Prop :=
  ∀ (A B C : Type) (f : A → B) (g : B → C), Surjective (g ∘ f) → Surjective g

/-- A bijection has exactly one inverse. -/
noncomputable def InverseExistsUnique : Prop := ∀ (A B : Type) (f : A → B), Bijective f → ∃! g, IsInverse f g

/-! ## Finite types -/

section

variable (N : NumberSystem)

/-- The interval of integers `{m, m + 1, …, n}`. It is empty if `n < m`. -/
noncomputable def Interval (m n : N.Z) : Subset N.Z := fun i => m ≤ i ∧ i ≤ n

/-- **The type `A` has `n` elements**, for an integer `n` of the number system `N`: `n ≥ 0` and there is a bijection
from `A` to `{1, …, n}`. -/
noncomputable def HasSize (A : Type) (n : N.Z) : Prop := 0 ≤ n ∧ ∃ f : A → Elem (Interval N 1 n), Bijective f

end

/-- **The type `A` is finite**: for some number system `N` and some integer `n ≥ 0` of `N`, there is a bijection
from `A` to `{1, …, n}`. Since number systems exist and are unique, "for some number system" is the same as "for
every number system"; this is the claim `SizeExistsUnique` below. A subset `S` is finite if the type `Elem S` is. -/
noncomputable def IsFinite (A : Type) : Prop := ∃ (N : NumberSystem) (n : N.Z), HasSize N A n

/-- **`A` is a finite set**: the statement `IsFinite A`, as an assumption. One writes
`variable {I : Type} [Finite I]` for "let `I` be a finite set". -/
class Finite (A : Type) : Prop where
  isFinite : IsFinite A

/-! ## Claims on finite types -/

/-- A finite type has exactly one size in every number system. -/
noncomputable def SizeExistsUnique : Prop := ∀ (N : NumberSystem) (A : Type), IsFinite A → ∃! n : N.Z, HasSize N A n

/-- The interval `{m, …, n}` with `m ≤ n + 1` has `n − m + 1` elements. -/
noncomputable def IntervalSize : Prop :=
  ∀ (N : NumberSystem) (m n : N.Z), m ≤ n + 1 → HasSize N (Elem (Interval N m n)) (n - m + 1)

/-- A subset of a finite type is finite. -/
noncomputable def SubsetFinite : Prop := ∀ (A : Type) (S : Subset A), IsFinite A → IsFinite (Elem S)

/-- The pairs of elements of two finite types form a finite type. -/
noncomputable def PairFinite : Prop := ∀ (A B : Type), IsFinite A → IsFinite B → IsFinite (Pair A B)

/-- The families `(x_v)` indexed by a finite type `V`, with `x_v` in a finite type `I v`, form a finite type. -/
noncomputable def PiFinite : Prop :=
  ∀ (V : Type) (I : V → Type), IsFinite V → (∀ v, IsFinite (I v)) → IsFinite ((v : V) → I v)

/-- The union of two finite subsets is finite. -/
noncomputable def UnionFinite : Prop :=
  ∀ (A : Type) (S T : Subset A), IsFinite (Elem S) → IsFinite (Elem T) → IsFinite (Elem (union S T))

/-- What this book claims and does not prove. -/
class Claims : Prop where
  compInjective : CompInjective
  compSurjective : CompSurjective
  injectiveOfComp : InjectiveOfComp
  surjectiveOfComp : SurjectiveOfComp
  inverseExistsUnique : InverseExistsUnique
  sizeExistsUnique : SizeExistsUnique
  intervalSize : IntervalSize
  subsetFinite : SubsetFinite
  pairFinite : PairFinite
  unionFinite : UnionFinite
  piFinite : PiFinite

end TheoryLayer.Sets
