import TheoryLayer.Books.Calculus

/-!
# Book: manifolds

This book builds on the earlier books and imports nothing else. **It assumes the claims of the book `Calculus`.**
It has two parts.

A manifold is a space together with its smooth functions, which near every point looks like an open subset of `ℝᴵ`
with its smooth functions.

**Part 1: spaces with functions.**

* A sheaf of functions on a space `M` gives, for every open subset `U` of `M`, a collection of real functions on
  `U`, such that the restriction of a function of the collection to a smaller open subset is in the collection, and
  a function which near every point of `U` is in the collection is in the collection. Nothing more general is meant
  by "sheaf" here.
* A space with functions is a space with a sheaf of functions; its functions are called *regular*.

The first claims describe the two sheaves used later, each in the form "there is exactly one sheaf of functions such
that a function is in it if and only if …": the functions induced on a subset of a space with functions (a function
is regular if near every point it is the restriction of a regular function of the ambient space); and the smooth
functions on `ℝᴵ`.

**Part 2: manifolds.** Assuming the first claims, the book names these two sheaves: `smoothFunctions N I` and
`inducedFunctions S`. As with topologies, neither is chosen automatically.

* A regular map between spaces with functions is a continuous map which pulls regular functions back to regular
  functions. An isomorphism is a regular bijection with regular inverse.
* A chart of a space with functions `M` is an isomorphism from an open subset `U` of `M`, with its induced
  functions, to an open subset `W` of some `ℝᴵ`, with its smooth functions.
* A manifold is a Hausdorff space with functions in which every point lies in the domain of a chart. No atlas is
  chosen: the charts are whatever isomorphisms exist.
* A smooth map between manifolds is a regular map. The regular functions of a manifold are its smooth functions.

The further claims: compositions of regular maps are regular; an open subset of `ℝᴵ` is a manifold; an open subset of
a manifold is a manifold; and a map between open subsets of `ℝᴵ` and `ℝᴶ` is regular exactly when it is smooth in the
sense of the book `Calculus`.
-/

namespace TheoryLayer.Manifolds

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Topology
open TheoryLayer.Calculus

/-! # Part 1: spaces with functions -/


/-! **The assumption of this book**: the claims of the book `Calculus` hold (and with them those of `Fields` and
`Topology`). -/
section

variable [Calculus.Claims]

/-! ## Sheaves of functions -/

section

variable (N : NumberSystem) {M : Type} [TopologicalSpace M]

variable (M) in
/-- A collection of real functions on each subset `U` of `M`. -/
noncomputable abbrev Functions : Type := (U : Subset M) → Subset (Elem U → N.R)

variable {N} in
/-- The restriction of a function `f` on `U` to a subset `V` of `U`. -/
noncomputable def restrict {U V : Subset M} (h : Included V U) (f : Elem U → N.R) : Elem V → N.R :=
  fun x => f ⟨x.val, h x.val x.mem⟩

/-- **The collection `𝒪` is a sheaf of functions on `M`**: it has functions only on open subsets; the restriction
of a function of `𝒪` to a smaller open subset is in `𝒪`; and a function on an open subset `U` which near every
point of `U` is in `𝒪` is in `𝒪`. -/
structure IsSheafOfFunctions (𝒪 : Functions N M) : Prop where
  isOpen : ∀ (U : Subset M) (f : Elem U → N.R), f ∈ 𝒪 U → IsOpen U
  restrict : ∀ (U V : Subset M) (h : Included V U) (f : Elem U → N.R), IsOpen V → f ∈ 𝒪 U → restrict h f ∈ 𝒪 V
  glue : ∀ (U : Subset M) (f : Elem U → N.R), IsOpen U →
    (∀ x : Elem U, ∃ (V : Subset M) (h : Included V U), IsOpen V ∧ x.val ∈ V ∧ Manifolds.restrict h f ∈ 𝒪 V) →
    f ∈ 𝒪 U

variable (M) in
/-- **A sheaf of functions on `M`**: a collection of real functions on the open subsets of `M` which is a sheaf of
functions. -/
structure SheafOfFunctions where
  functions : Functions N M
  isSheafOfFunctions : IsSheafOfFunctions N functions

variable (M) in
/-- **A space with functions**: a space `M` with a sheaf of functions on it. One writes
`variable {M : Type} [TopologicalSpace M] [SpaceWithFunctions N M]`. -/
class SpaceWithFunctions where
  sheaf : SheafOfFunctions N M

/-- **The function `f` on `U` is regular**: it belongs to the sheaf of functions of `M`. -/
noncomputable def IsRegular [SpaceWithFunctions N M] (U : Subset M) (f : Elem U → N.R) : Prop :=
  f ∈ (SpaceWithFunctions.sheaf (N := N) (M := M)).functions U

end

/-! ## The first claims -/

/-- **The functions induced on a subset `S` of a space with functions `M`** exist and are unique. Let `S` have the
topology of a subset. There is exactly one sheaf of functions on `S` such that a function `g` on a subset `V` of `S`
is in it if and only if `V` is open in `S` and near every point of `V` the function `g` is the restriction of a
regular function of `M`: there are a subset `U` of `M` containing the point and a regular function `f` on `U` with
`g y = f y` for all `y` in `V` and `U`. -/
noncomputable def InducedExistsUnique : Prop :=
  ∀ (N : NumberSystem) (M : Type) [TopologicalSpace M] [SpaceWithFunctions N M] (S : Subset M),
    let _ := subsetSpace S
    ∃! 𝒪 : SheafOfFunctions N (Elem S), ∀ (V : Subset (Elem S)) (g : Elem V → N.R),
      g ∈ 𝒪.functions V ↔ IsOpen V ∧ ∀ x : Elem V, ∃ (U : Subset M) (f : Elem U → N.R),
        IsRegular N U f ∧ x.val.val ∈ U ∧ ∀ (y : Elem V) (hy : y.val.val ∈ U), g y = f ⟨y.val.val, hy⟩

/-- **The smooth functions on `ℝᴵ`** form a sheaf of functions, in exactly one way: there is exactly one sheaf of
functions on the space `ℝᴵ` such that a function `g` on a subset `U` is in it if and only if `g` is smooth on `U`. -/
noncomputable def SmoothExistsUnique : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I],
    let _ := vectorSpace N I
    ∃! 𝒪 : SheafOfFunctions N (Vec N.R I),
      ∀ (U : Subset (Vec N.R I)) (g : Elem U → N.R), g ∈ 𝒪.functions U ↔ IsSmoothFunction N U g

end

/-- **The first claims of this book.** They include the claims of the book `Calculus`, which the book assumes. -/
class Claims1 : Prop extends calculus : Calculus.Claims where
  inducedExistsUnique : InducedExistsUnique
  smoothExistsUnique : SmoothExistsUnique

section

variable [claims1 : Claims1]

/-! # Part 2: manifolds

From here on the first claims are assumed. -/

/-! ## The spaces with functions -/

/-- **A subset `S` of a space with functions**, with the topology of a subset, as a space with functions: a function
is regular if near every point it is the restriction of a regular function of the ambient space. -/
noncomputable abbrev inducedFunctions {N : NumberSystem} {M : Type} [TopologicalSpace M] [SpaceWithFunctions N M]
    (S : Subset M) : @SpaceWithFunctions N (Elem S) (subsetSpace S) :=
  @SpaceWithFunctions.mk N (Elem S) (subsetSpace S) (the (claims1.inducedExistsUnique N M S))

/-- **The space `ℝᴵ`** as a space with functions: the regular functions are the smooth functions. -/
noncomputable abbrev smoothFunctions (N : NumberSystem) (I : Type) [Finite I] :
    @SpaceWithFunctions N (Vec N.R I) (vectorSpace N I) :=
  @SpaceWithFunctions.mk N (Vec N.R I) (vectorSpace N I) (the (claims1.smoothExistsUnique N I))

/-! ## Regular maps -/

section

variable (N : NumberSystem) {M M' M'' : Type} [TopologicalSpace M] [SpaceWithFunctions N M]
  [TopologicalSpace M'] [SpaceWithFunctions N M'] [TopologicalSpace M''] [SpaceWithFunctions N M'']

/-- **`F` is a regular map**: it is continuous, and for every regular function `g` on a subset `V` of `M'`, the
function `x ↦ g (F x)` on the preimage of `V` is regular. -/
noncomputable def IsRegularMap (F : M → M') : Prop :=
  Continuous F ∧ ∀ (V : Subset M') (g : Elem V → N.R), IsRegular N V g →
    IsRegular N (preimage F V) (fun x => g ⟨F x.val, x.mem⟩)

/-- **`F` is an isomorphism** of spaces with functions: it is a regular bijection whose inverse is regular. -/
noncomputable def IsIsomorphism
    (F : M → M') : Prop := IsRegularMap N F ∧ ∃ G : M' → M, Sets.IsInverse F G ∧ IsRegularMap N G

/-! ## Manifolds -/

/-- **`φ` is a chart** of `M`, from the subset `U` of `M` to the subset `W` of `ℝᴵ`: `U` is open in `M`, `W` is open
in `ℝᴵ`, and `φ` is an isomorphism from `U` with its induced functions to `W` with the smooth functions. -/
noncomputable def IsChart {I : Type} [Finite I] (U : Subset M) (W : Subset (Vec N.R I)) (φ : Elem U → Elem W) : Prop :=
  IsOpen U ∧ IsOpenInVectors N W ∧
    (let _ := subsetSpace U
     let _ : SpaceWithFunctions N (Elem U) := inducedFunctions U
     let _ := vectorSpace N I
     let _ : SpaceWithFunctions N (Vec N.R I) := smoothFunctions N I
     let _ := subsetSpace W
     let _ : SpaceWithFunctions N (Elem W) := inducedFunctions W
     IsIsomorphism N φ)

variable (M) in
/-- **`M` is a manifold**: it is Hausdorff, and every point lies in the domain of a chart. -/
noncomputable def IsManifold : Prop :=
  IsHausdorff M ∧ ∀ x : M, ∃ (U : Subset M) (I : Type) (_ : Finite I) (W : Subset (Vec N.R I))
    (φ : Elem U → Elem W), x ∈ U ∧ IsChart N U W φ

variable (M) in
/-- **A manifold**: a space with functions which satisfies `IsManifold`. One writes
`variable {M : Type} [TopologicalSpace M] [SpaceWithFunctions N M] [Manifold N M]` for "let `M` be a manifold". -/
class Manifold : Prop where
  isManifold : IsManifold N M

/-- **`F` is a smooth map** between manifolds: it is a regular map. -/
noncomputable def IsSmoothMap [Manifold N M] [Manifold N M'] (F : M → M') : Prop := IsRegularMap N F

end

/-! ## Claims about manifolds -/

/-- The composition of regular maps is regular. -/
noncomputable def CompRegular : Prop :=
  ∀ (N : NumberSystem) (M M' M'' : Type) [TopologicalSpace M] [SpaceWithFunctions N M] [TopologicalSpace M']
    [SpaceWithFunctions N M'] [TopologicalSpace M''] [SpaceWithFunctions N M''] (F : M → M') (G : M' → M''),
    IsRegularMap N F → IsRegularMap N G → IsRegularMap N (G ∘ F)

/-- An open subset `W` of `ℝᴵ`, with the functions induced from the smooth functions, is a manifold. -/
noncomputable def OpenInVectorsIsManifold : Prop :=
  ∀ (N : NumberSystem) (I : Type) [Finite I] (W : Subset (Vec N.R I)), IsOpenInVectors N W →
    let _ := vectorSpace N I
    let _ : SpaceWithFunctions N (Vec N.R I) := smoothFunctions N I
    let _ := subsetSpace W
    let _ : SpaceWithFunctions N (Elem W) := inducedFunctions W
    IsManifold N (Elem W)

/-- An open subset `U` of a manifold, with its induced functions, is a manifold. -/
noncomputable def OpenSubsetIsManifold : Prop :=
  ∀ (N : NumberSystem) (M : Type) [TopologicalSpace M] [SpaceWithFunctions N M] [Manifold N M] (U : Subset M),
    IsOpen U →
    let _ := subsetSpace U
    let _ : SpaceWithFunctions N (Elem U) := inducedFunctions U
    IsManifold N (Elem U)

/-- A map from an open subset `W` of `ℝᴵ` to a subset `W'` of `ℝᴶ`, both with the functions induced from the smooth
functions, is regular exactly when it is smooth in the sense of the book `Calculus`. -/
noncomputable def RegularIffSmooth : Prop :=
  ∀ (N : NumberSystem) (I J : Type) [Finite I] [Finite J] (W : Subset (Vec N.R I)) (W' : Subset (Vec N.R J))
    (F : Elem W → Elem W'), IsOpenInVectors N W →
    let _ := vectorSpace N I
    let _ : SpaceWithFunctions N (Vec N.R I) := smoothFunctions N I
    let _ := subsetSpace W
    let _ : SpaceWithFunctions N (Elem W) := inducedFunctions W
    let _ := vectorSpace N J
    let _ : SpaceWithFunctions N (Vec N.R J) := smoothFunctions N J
    let _ := subsetSpace W'
    let _ : SpaceWithFunctions N (Elem W') := inducedFunctions W'
    IsRegularMap N F ↔ IsSmooth N W (fun x => (F x).val)

end

/-- What this book claims and does not prove: the first claims, and the claims about manifolds. -/
class Claims : Prop extends manifolds1 : Claims1 where
  compRegular : CompRegular
  openInVectorsIsManifold : OpenInVectorsIsManifold
  openSubsetIsManifold : OpenSubsetIsManifold
  regularIffSmooth : RegularIffSmooth

end TheoryLayer.Manifolds
