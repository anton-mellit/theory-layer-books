import TheoryLayer.Drafts.FiniteAdeles
import TheoryLayer.Drafts.ArchimedeanDiscreteSeries

/-!
# Book: automorphic forms on unitary groups

This book builds on the earlier books and imports nothing else. **It assumes the claims of the books `FiniteAdeles`
and `ArchimedeanDiscreteSeries`.** It provides two kinds of automorphic forms on unitary groups: forms of
discrete series type, on a unitary group which is indefinite at the real places, and algebraic automorphic forms, on a
unitary group which is definite at the real places.

Let `E` be a CM field, `F = E⁺` its totally real fixed field, and `V` the set of real places of `F` (identified
with the complex places of `E`; `V` is finite by a claim of the book `NumberFields`). Let `H` be an
invertible Hermitian matrix with entries in `E`, indexed by a finite set, and `G = U(H)` its unitary group over `F`,
with the rational points `G(F)`, the adelic group `G(𝔸_{F,f})` and its open compact subgroups `K` of the book
`FiniteAdeles`.

* **Signature.** At a real place `τ` of `F`, the group `G(F_τ)` is the unitary group of the complex Hermitian matrix
  `σ(H)`, where `σ` is an automorphism of `ℂ` extending `τ` and `σ(H)` is `σ` applied to every entry of `H`. `H` has
  **signature `(p, q)` at every real place** if every `σ(H)` is `M* J M` for an invertible complex matrix `M`, where
  `J = diag(1, …, 1, −1, …, −1)` has `p` entries `1` (the matrix of the book `DiscreteSeries`); `H` is **totally
  definite** if every `σ(H)` is `M* M` (signature `(n, 0)`, `J = 1`).
* **Archimedean frames.** A frame `(σ, M)` with model `J` chooses, at every real place `τ`, an automorphism `σ_τ` of `ℂ`
  extending `τ` and an invertible complex matrix `M_τ` with `σ_τ(H) = M_τ* J M_τ`. The map `g ↦ M_τ g M_τ⁻¹`
  identifies `G(F_τ)` with the group of `J`: `U(p,q)` in the indefinite case, `U(n)` in the definite case. So the frame
  identifies `G_∞ = ∏_τ G(F_τ)` with the power `U(p,q)^V` of the book `ArchimedeanDiscreteSeries`, and with `U(n)^V`
  in the definite case.
* **The archimedean image** `ι(γ)` of a rational point `γ ∈ G(F)` is the family `ι(γ)_τ = M_τ σ_τ(γ) M_τ⁻¹`: the
  diagonal embedding `G(F) → G_∞` followed by these identifications. It is described by the relation
  `ι(γ)_τ M_τ = M_τ σ_τ(γ)`, so that no inverse is formed.
* **Automorphic forms of level `K` and archimedean type `(a, b, A, B)`** (the indefinite case, `p, q ≥ 1`). A function
  `φ` on `G(F) \ G(𝔸_F) / K`, where `G(𝔸_F) = G_∞ × G(𝔸_{F,f})`, is written as a function `f` on `G(𝔸_{F,f})` whose
  values are functions on `G_∞ = U(p,q)^V`: `f(g)(x) = φ(x g)`. Invariance under `γ ∈ G(F)`, which acts diagonally,
  reads `f(γ g)(ι(γ) x) = f(g)(x)`. An automorphic form is such an `f`, with values in the fibre
  `⊗_τ (A_τ ⊗ B_τ)` of the book `ArchimedeanDiscreteSeries`, which is right invariant under `K`, bounded, and of
  archimedean type `(a, b, A, B)` at every `g`: `f(g)` is smooth, covariant under `(U(p) × U(q))^V`, and satisfies the
  first-order equations of the book `DiscreteSeries` at every place. The function `f` is defined on the elements of
  `G(𝔸_{F,f})` only: it has no values at other matrices of finite adeles.
* **Algebraic automorphic forms of level `K` and weight `ρ`** (the definite case). For a totally definite `H`, indexed
  by a finite set `I`, and a representation `ρ` of the compact group `U(I)^V` on `ℂᵂ`, an algebraic automorphic form
  is a function `f : G(𝔸_{F,f}) → ℂᵂ` with `f(g k) = f(g)` for `k ∈ K` and `f(γ g) = ρ(ι(γ)) f(g)` for `γ ∈ G(F)`.

**The scalar description.** Forms of discrete series type are often described by scalar functions: the bounded
continuous complex functions `φ` on `G(F) \ G(𝔸_F) / K` with `R(e_∞) φ = φ`, where `e_∞` is the conjugate of the
matrix coefficient of a highest weight vector in the lowest `K_∞`-type of the discrete series at every real place. In
this book:
* the forms are vector valued: `f` takes values in the whole lowest `K_∞`-type `⊗_τ (A_τ ⊗ B_τ)`, and the scalar
  functions correspond to its coordinate along a highest weight vector;
* the archimedean projector, `R(e_∞) φ = φ`, is replaced by the archimedean type: the covariance under `K_∞` and
  Schmid's first-order equations, which cut out the discrete series by its lowest `K`-type (the book
  `DiscreteSeries`);
* continuity is not required separately: it follows from the right invariance under `K` and the smoothness of every
  `f(g)`;
* projectors at the finite places are not included.

The algebraic automorphic forms here are those of trivial character; their weight is usually an algebraic
representation of `G`, with a highest weight `λ_τ` at every real place `τ`, which `γ ∈ G(F)` reaches through its images
at the real places. Here it is a representation `ρ` of `U(I)^V`, and `γ` acts by `ρ(ι(γ))`.

The claims: frames exist when `H` has the corresponding signature at every real place, and every rational point has
exactly one archimedean image; the automorphic forms of a given level and type, and the algebraic automorphic forms of
a given level and weight, form complex vector spaces; the algebraic automorphic forms of a given level form a
finite-dimensional space (by the finiteness of the double cosets `G(F) \ G(𝔸_{F,f}) / K`). Finite dimension means
that finitely many forms span the space: every form is a complex combination of them.

For the automorphic forms of a given level and type, finite dimension rests on two finiteness statements and an
analytic one: there are finitely many double cosets
`G(F) r_d K` (the book `FiniteAdeles`); for each, the rational points `γ` with `γ r_d ∈ r_d K` give an arithmetic
subgroup `Γ(r_d, K)` of `U(p,q)^V`; and an automorphic form is determined by the functions `Φ(r_d)`, which are bounded,
of archimedean type and invariant under `Γ(r_d, K)`. **The claim `FiniteDimensionReduction`** says that finite
dimension of these invariant functions gives finite dimension of the automorphic forms. **That the invariant functions
form a finite-dimensional space is a conjecture**, for the gap `2000 n³` at every place and for the smallest gap,
`2`. (The route to a proof: `Γ \ U(p,q)^V` has finite volume, so bounded functions are square integrable there; the
discrete series occurs with finite multiplicity in `L²(Γ \ U(p,q)^V)`; and Schmid's realisation of the discrete series
by the equations, which is not proved yet — see the conjectures of the book `DiscreteSeries` — identifies the
solutions with that part.)
-/

namespace TheoryLayer.AutomorphicForms

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Topology
open TheoryLayer.UnitaryGroup
open TheoryLayer.Representations
open TheoryLayer.HighestWeight
open TheoryLayer.FunctionsOnGroups
open TheoryLayer.FunctionsOnPowers
open TheoryLayer.DiscreteSeries
open TheoryLayer.ArchimedeanDiscreteSeries
open TheoryLayer.AlgebraicNumbers
open TheoryLayer.NumberFields
open TheoryLayer.Rings
open TheoryLayer.FiniteAdeles

/-! ## The real places -/

section

variable [Fields.Claims] [Arithmetic.Claims1]

variable (N : NumberSystem) (E : Subset N.C) in
/-- **The real places** of the fixed field `F = E⁺`: the ring homomorphisms `τ : F → ℝ`. For a CM field `E` they are
the places at infinity of the totally real field `F`. -/
noncomputable abbrev InfinitePlace : Type := RealPlace N (fixedField N E)

end

/-- **The assumptions of this book**: the claims of the books `FiniteAdeles` and `ArchimedeanDiscreteSeries`. (They
include those of `NumberFields`, by which the real places form a finite set.) -/
class Claims1 : Prop extends finiteAdeles : FiniteAdeles.Claims,
    archimedeanDiscreteSeries : ArchimedeanDiscreteSeries.Claims

/-! ## Signatures, frames and archimedean images

From here on the assumptions are assumed. -/

section

variable [TheoryLayer.AutomorphicForms.Claims1]

section

variable {N : NumberSystem} {I : Type} [Finite I]

/-- **`σ(M)`**: the map `σ` applied to every entry of the matrix `M`. -/
noncomputable def entrywise {J : Type} (σ : N.C → N.C) (M : Matrix N.C I J) : Matrix N.C I J := fun i j => σ (M i j)

/-- **`H` is equivalent to `J` at every real place**: for every automorphism `σ` of `ℂ` there is an invertible complex
matrix `M` with `σ(H) = M* J M`. For `H` with entries in a CM field `E` and `σ` extending a real place `τ` of `E⁺`,
`σ(H)` is the matrix of `H` at `τ`: it is Hermitian when `H` is (since `σ(z̄) = conj(σ z)` on `E`), and it depends on
`τ` only up to complex conjugation. -/
noncomputable def IsEquivalentAtEveryPlace (H J : Matrix N.C I I) : Prop :=
  ∀ σ, IsAutomorphism N σ → ∃ M, IsInvertible M ∧ entrywise σ H = product (adjoint M) (product J M)

/-- **`H` has signature `(p, q)` at every real place**: for every automorphism `σ` of `ℂ` there is an invertible complex
matrix `M` with `σ(H) = M* J M`, where `J = diag(1, …, 1, −1, …, −1)` has `p` entries `1`. By Sylvester's law of
inertia this says that `H`, a Hermitian matrix, has `p` positive and `q` negative eigenvalues at every real place.
(For `σ = 1` it implies that `H` is Hermitian and invertible.) -/
noncomputable def HasSignature (p q : N.Z) [Finite (Index N (p + q))] (H : Matrix N.C (Idx N p q) (Idx N p q)) : Prop :=
  IsEquivalentAtEveryPlace H (signMatrix N p q)

/-- **`H` is totally definite**: for every automorphism `σ` of `ℂ` there is an invertible complex matrix `M` with
`σ(H) = M* M`. So `H` is positive definite at every real place: it has signature `(n, 0)`, and `G(F_τ)` is the
compact group `U(n)`. -/
noncomputable def IsTotallyDefinite (H : Matrix N.C I I) : Prop := IsEquivalentAtEveryPlace H (identity I)

variable {E : Subset N.C} [CMField N E]

/-- **`(σ, M)` is an archimedean frame for `H` with model `J`**: at every real place `τ` of `F = E⁺`,
* `σ τ` is an automorphism of `ℂ` which extends `τ`: `σ τ z = τ z` for `z ∈ F`;
* `M τ` is an invertible complex matrix with `σ τ (H) = (M τ)* J (M τ)`.

The matrix `M τ` identifies `G(F_τ)`, the unitary group of the Hermitian matrix `σ τ (H)`, with the unitary group of
`J` (`U(p,q)` for `J = diag(1, …, 1, −1, …, −1)`, `U(n)` for `J = 1`), by `g ↦ M τ g (M τ)⁻¹`. -/
structure IsArchimedeanFrame (H J : Matrix N.C I I) (σ : InfinitePlace N E → N.C → N.C)
    (M : InfinitePlace N E → Matrix N.C I I) : Prop where
  isAutomorphism : ∀ τ, IsAutomorphism N (σ τ)
  extendsPlace : ∀ (τ : InfinitePlace N E) (z : Elem (fixedField N E)), σ τ z.val = Complex.ofReal (τ.val z)
  invertible : ∀ τ, IsInvertible (M τ)
  equivalence : ∀ τ, entrywise (σ τ) H = product (adjoint (M τ)) (product J (M τ))

/-- **`x` is the archimedean image `ι(γ)` of `γ`**, for the frame `(σ, M)`: `x` is a family of elements of a group of
matrices `G` (in the claims, the unitary group of the model `J` of the frame), one at each real place, with
`x_τ M τ = M τ σ τ (γ)` at every real place `τ`; that is, `x_τ = M τ σ τ (γ) (M τ)⁻¹`. For a rational point `γ` this
is its diagonal image in `G_∞ = ∏_τ G(F_τ)`, carried to `G^V` by the frame. -/
noncomputable def IsArchimedeanImage {G : Subset (Matrix N.C I I)} (σ : InfinitePlace N E → N.C → N.C)
    (M : InfinitePlace N E → Matrix N.C I I) (γ : Matrix N.C I I) (x : Power (InfinitePlace N E) G) : Prop :=
  ∀ τ, product (x τ).val (M τ) = product (M τ) (entrywise (σ τ) γ)

end

/-! ## Automorphic forms: the indefinite case

Here `p, q ≥ 1` (in the claims), `H` is indexed by `{1, …, p + q}` and has signature `(p, q)` at every real place,
and the archimedean group is `U(p,q)^V`. The data `a`, `b`, `A`, `B` at the real places are those of the book
`ArchimedeanDiscreteSeries`, and so are the facts `hG`, `hc` and `hR` that `U(p,q)` is a closed group of matrices and a
real form. -/

section

variable {N : NumberSystem} {E : Subset N.C} [CMField N E] {p q : N.Z} [Finite (Index N p)] [Finite (Index N q)]
  [Finite (Index N (p + q))] {JA JB : InfinitePlace N E → Type} [∀ τ, Finite (JA τ)] [∀ τ, Finite (JB τ)]

/-- **`f` is an automorphic form of level `K` and archimedean type `(a, b, A, B)`** on the unitary group `G = U(H)`, for
the archimedean frame `(σ, M)`, in vector-valued form. Here `f` assigns to every `g ∈ G(𝔸_{F,f})` a function `f(g)` on
`U(p,q)^V`, with values in the fibre `⊗_τ (A_τ ⊗ B_τ)`; it stands for the function `φ(x g) = f(g)(x)` on `G(𝔸_F) = G_∞ ×
G(𝔸_{F,f})`. The conditions:
* **level `K`**: `f(g k) = f(g)` for `k ∈ K`;
* **archimedean type**: every `f(g)` is of archimedean type `(a, b, A, B)` (`IsArchimedeanType` of the book
  `ArchimedeanDiscreteSeries`): it is smooth, covariant under `(U(p) × U(q))^V`, and satisfies the equations of the
  book `DiscreteSeries` at every place. This replaces the condition `R(e_∞) φ = φ` of the scalar description;
* **automorphy**: `f(γ g)(ι(γ) x) = f(g)(x)` for every rational point `γ ∈ G(F)`, where `ι(γ)` is the archimedean
  image of `γ` and `ι(γ) x` is the product taken at each place. This is `φ(γ y) = φ(y)` for `y ∈ G(𝔸_F)`;
* **boundedness**: there is a real number `C` with `|f(g)(x)_i|² ≤ C` for all `g`, `x` and coordinates `i`. -/
structure IsAutomorphicForm (H : Matrix N.C (Idx N p q) (Idx N p q)) (hH : IsMatrixOver N E H)
    (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C (Idx N p q) (Idx N p q))
    (K : Subset (Matrix (FiniteAdele N E) (Idx N p q) (Idx N p q)))
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (a : InfinitePlace N E → Weight N p) (b : InfinitePlace N E → Weight N q)
    (A : (τ : InfinitePlace N E) → Un N p → Matrix N.C (JA τ) (JA τ))
    (B : (τ : InfinitePlace N E) → Un N q → Matrix N.C (JB τ) (JB τ))
    (f : Elem (adelicUnitaryGroup N E H hH) → Power (InfinitePlace N E) (unitaryPQ N p q) → Vec N.C (Fibre JA JB)) :
    Prop where
  level : ∀ (g gk : Elem (adelicUnitaryGroup N E H hH)) (k : Matrix (FiniteAdele N E) (Idx N p q) (Idx N p q)),
    k ∈ K → gk.val = ringProduct g.val k → f gk = f g
  archimedeanType : ∀ g, IsArchimedeanType hG hc hR a b A B (f g)
  automorphy : ∀ (γ : Matrix N.C (Idx N p q) (Idx N p q)) (hγ : γ ∈ unitaryGroupOver N E H)
    (g γg : Elem (adelicUnitaryGroup N E H hH)) (y x yx : Power (InfinitePlace N E) (unitaryPQ N p q)),
    γg.val = ringProduct (adelicMatrix N E γ hγ.1) g.val → IsArchimedeanImage σ M γ y →
    (∀ τ, (yx τ).val = product (y τ).val (x τ).val) → f γg yx = f g x
  bounded : ∃ C : N.R, ∀ g x i, Complex.normSq (f g x i) ≤ C


/-- **The arithmetic subgroup `Γ(g, K)`** of `U(p,q)^V` attached to `g ∈ G(𝔸_{F,f})` and a subgroup `K`: the
archimedean images of the rational points `γ ∈ G(F)` with `γ g ∈ g K`, that is `γ ∈ g K g⁻¹`. -/
noncomputable def arithmeticSubgroup (H : Matrix N.C (Idx N p q) (Idx N p q)) (hH : IsMatrixOver N E H)
    (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C (Idx N p q) (Idx N p q))
    (K : Subset (Matrix (FiniteAdele N E) (Idx N p q) (Idx N p q))) (g : Elem (adelicUnitaryGroup N E H hH)) :
    Subset (Power (InfinitePlace N E) (unitaryPQ N p q)) := fun y =>
  ∃ (γ : Matrix N.C (Idx N p q) (Idx N p q)) (hγ : γ ∈ unitaryGroupOver N E H)
    (k : Matrix (FiniteAdele N E) (Idx N p q) (Idx N p q)),
    k ∈ K ∧ ringProduct (adelicMatrix N E γ hγ.1) g.val = ringProduct g.val k ∧ IsArchimedeanImage σ M γ y

/-- **`f` is a bounded function of archimedean type invariant under `Γ`**: `f` is of archimedean type (the book
`ArchimedeanDiscreteSeries`), `f(y x) = f(x)` for every `y ∈ Γ` (the product taken at each place), and the coordinates
of the values of `f` are bounded. For `Γ = Γ(g, K)` and an automorphic form `Φ` of level `K`, the function
`x ↦ Φ(g)(x)` is of this kind. -/
noncomputable def IsInvariantBoundedFunction (Γ : Subset (Power (InfinitePlace N E) (unitaryPQ N p q)))
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (a : InfinitePlace N E → Weight N p) (b : InfinitePlace N E → Weight N q)
    (A : (τ : InfinitePlace N E) → Un N p → Matrix N.C (JA τ) (JA τ))
    (B : (τ : InfinitePlace N E) → Un N q → Matrix N.C (JB τ) (JB τ))
    (f : Power (InfinitePlace N E) (unitaryPQ N p q) → Vec N.C (Fibre JA JB)) : Prop :=
  IsArchimedeanType hG hc hR a b A B f ∧
  (∀ y x yx : Power (InfinitePlace N E) (unitaryPQ N p q), y ∈ Γ →
    (∀ τ, (yx τ).val = product (y τ).val (x τ).val) → f yx = f x) ∧
  ∃ C : N.R, ∀ x i, Complex.normSq (f x i) ≤ C
end

/-! ## Algebraic automorphic forms: the definite case

Here `H` is indexed by a finite set `I` and is totally definite, and the archimedean group is the compact group
`U(I)^V`, a power in the sense of the book `FunctionsOnPowers`. -/

section

variable {N : NumberSystem} {I : Type} [Finite I] {W : Type} [Finite W]

/-- **`ρ` is a representation of the power `G^V`** of a group of matrices `G` on `ℂᵂ`: `ρ(1) = 1`,
`ρ(g h) = ρ(g) ρ(h)` (the product `g h` being taken at each place), and `ρ` is continuous, for the topology of `G^V`
and that of the complex matrices. The tensor product over the places of representations `ρ_v` of `G` is one. -/
structure IsRepresentationOfPower {V : Type} [Finite V] {G : Subset (Matrix N.C I I)}
    (ρ : Power V G → Matrix N.C W W) : Prop where
  map_one : ∀ e : Power V G, (∀ v, (e v).val = identity I) → ρ e = identity W
  map_mul : ∀ g h gh : Power V G, (∀ v, (gh v).val = product (g v).val (h v).val) → ρ gh = product (ρ g) (ρ h)
  continuous :
    let _ := powerSpace V G
    let _ := matrixSpace N W
    Continuous ρ

variable {E : Subset N.C} [CMField N E]

/-- **`f` is an algebraic automorphic form of level `K` and weight `ρ`** on the definite unitary group `G = U(H)`, for
the archimedean frame `(σ, M)` (with model `J = 1`), with trivial character. Here `f : G(𝔸_{F,f}) → ℂᵂ` and `ρ` is a
function on `U(I)^V` (in the claim of finite dimension, a representation), and:
* **level `K`**: `f(g k) = f(g)` for `k ∈ K`;
* **automorphy**: `f(γ g) = ρ(ι(γ)) f(g)` for every rational point `γ ∈ G(F)`, where `ι(γ)` is the archimedean image
  of `γ`. -/
structure IsAlgebraicAutomorphicForm (H : Matrix N.C I I) (hH : IsMatrixOver N E H)
    (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C I I)
    (K : Subset (Matrix (FiniteAdele N E) I I)) (ρ : Power (InfinitePlace N E) (unitary N I) → Matrix N.C W W)
    (f : Elem (adelicUnitaryGroup N E H hH) → Vec N.C W) : Prop where
  level : ∀ (g gk : Elem (adelicUnitaryGroup N E H hH)) (k : Matrix (FiniteAdele N E) I I),
    k ∈ K → gk.val = ringProduct g.val k → f gk = f g
  automorphy : ∀ (γ : Matrix N.C I I) (hγ : γ ∈ unitaryGroupOver N E H) (g γg : Elem (adelicUnitaryGroup N E H hH))
    (x : Power (InfinitePlace N E) (unitary N I)),
    γg.val = ringProduct (adelicMatrix N E γ hγ.1) g.val → IsArchimedeanImage σ M γ x → f γg = apply (ρ x) (f g)

end

/-! ## Frames and archimedean images exist -/

/-- **Archimedean frames exist**: if `H` is equivalent to `J` at every real place (for instance, if `H` has signature
`(p, q)` at every real place and `J = diag(1, …, 1, −1, …, −1)`, or if `H` is totally definite and `J = 1`), then
there is an archimedean frame for `H` with model `J`. -/
noncomputable def ArchimedeanFrameExists : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H J : Matrix N.C I I),
    IsEquivalentAtEveryPlace H J →
    ∃ (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C I I), IsArchimedeanFrame H J σ M

/-- **The archimedean image exists and is unique**, in the indefinite case: for an archimedean frame `(σ, M)` for
`H` with model `J = diag(1, …, 1, −1, …, −1)` and a rational point `γ ∈ G(F)`, there is exactly one family `x` of
elements of `U(p,q)`, one at each real place, with `x_τ M τ = M τ σ τ (γ)` for every `τ`. -/
noncomputable def ArchimedeanImageExistsUnique : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (p q : N.Z) [Finite (Index N (p + q))]
    (H : Matrix N.C (Idx N p q) (Idx N p q)) (σ : InfinitePlace N E → N.C → N.C)
    (M : InfinitePlace N E → Matrix N.C (Idx N p q) (Idx N p q)), IsArchimedeanFrame H (signMatrix N p q) σ M →
    ∀ γ, γ ∈ unitaryGroupOver N E H →
      ∃! x : Power (InfinitePlace N E) (unitaryPQ N p q), IsArchimedeanImage σ M γ x

/-- **The archimedean image exists and is unique**, in the definite case: for an archimedean frame `(σ, M)` for `H`
with model `J = 1` and a rational point `γ ∈ G(F)`, there is exactly one family `x` of unitary matrices, one at each
real place, with `x_τ M τ = M τ σ τ (γ)` for every `τ`. -/
noncomputable def DefiniteImageExistsUnique : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H : Matrix N.C I I)
    (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C I I),
    IsArchimedeanFrame H (identity I) σ M → ∀ γ, γ ∈ unitaryGroupOver N E H →
      ∃! x : Power (InfinitePlace N E) (unitary N I), IsArchimedeanImage σ M γ x

/-! ## The forms form vector spaces -/

/-- **The automorphic forms of level `K` and archimedean type `(a, b, A, B)` form a complex vector space**: `0` is
one, and so are the sum of two of them and a complex multiple of one. -/
noncomputable def AutomorphicFormsSubspace : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)]
    [Finite (Index N (p + q))] (H : Matrix N.C (Idx N p q) (Idx N p q)) (hH : IsMatrixOver N E H)
    (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C (Idx N p q) (Idx N p q))
    (K : Subset (Matrix (FiniteAdele N E) (Idx N p q) (Idx N p q)))
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (a : InfinitePlace N E → Weight N p) (b : InfinitePlace N E → Weight N q) (JA JB : InfinitePlace N E → Type)
    [∀ τ, Finite (JA τ)] [∀ τ, Finite (JB τ)] (A : (τ : InfinitePlace N E) → Un N p → Matrix N.C (JA τ) (JA τ))
    (B : (τ : InfinitePlace N E) → Un N q → Matrix N.C (JB τ) (JB τ)),
    IsAutomorphicForm H hH σ M K hG hc hR a b A B (fun _ _ => zero N) ∧
    (∀ f f' f'' : Elem (adelicUnitaryGroup N E H hH) → Power (InfinitePlace N E) (unitaryPQ N p q) →
        Vec N.C (Fibre JA JB),
      (∀ g x i, f'' g x i = f g x i + f' g x i) →
      IsAutomorphicForm H hH σ M K hG hc hR a b A B f → IsAutomorphicForm H hH σ M K hG hc hR a b A B f' →
      IsAutomorphicForm H hH σ M K hG hc hR a b A B f'') ∧
    ∀ (c : N.C) (f f' : Elem (adelicUnitaryGroup N E H hH) → Power (InfinitePlace N E) (unitaryPQ N p q) →
        Vec N.C (Fibre JA JB)),
      (∀ g x i, f' g x i = c * f g x i) →
      IsAutomorphicForm H hH σ M K hG hc hR a b A B f → IsAutomorphicForm H hH σ M K hG hc hR a b A B f'

/-- **The algebraic automorphic forms of level `K` and weight `ρ` form a complex vector space**: `0` is one, and so are
the sum of two of them and a complex multiple of one. -/
noncomputable def AlgebraicFormsSubspace : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H : Matrix N.C I I)
    (hH : IsMatrixOver N E H) (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C I I)
    (K : Subset (Matrix (FiniteAdele N E) I I)) (W : Type) [Finite W]
    (ρ : Power (InfinitePlace N E) (unitary N I) → Matrix N.C W W),
    IsAlgebraicAutomorphicForm H hH σ M K ρ (fun _ => zero N) ∧
    (∀ f f' f'' : Elem (adelicUnitaryGroup N E H hH) → Vec N.C W, (∀ g w, f'' g w = f g w + f' g w) →
      IsAlgebraicAutomorphicForm H hH σ M K ρ f → IsAlgebraicAutomorphicForm H hH σ M K ρ f' →
      IsAlgebraicAutomorphicForm H hH σ M K ρ f'') ∧
    ∀ (c : N.C) (f f' : Elem (adelicUnitaryGroup N E H hH) → Vec N.C W), (∀ g w, f' g w = c * f g w) →
      IsAlgebraicAutomorphicForm H hH σ M K ρ f → IsAlgebraicAutomorphicForm H hH σ M K ρ f'

/-! ## Finite dimension -/

/-- **The algebraic automorphic forms of a given level form a finite-dimensional space.** Let `E` be a CM field, `H` an
invertible Hermitian matrix with entries in `E` which is totally definite, `(σ, M)` an archimedean frame for `H` with
model `J = 1`, `K` an open compact subgroup of `G(𝔸_{F,f})` and `ρ` a representation of `U(I)^V`. Then there are
finitely many algebraic automorphic forms `e_d` of level `K` and weight `ρ` such that every such form is
`∑_d c_d e_d` for some complex numbers `c_d`. (A form is determined by its values at representatives of the finitely
many double cosets `G(F) \ G(𝔸_{F,f}) / K`: the claim `DoubleCosetsFinite` of the book `FiniteAdeles`.) -/
noncomputable def AlgebraicFormsFiniteDimensional : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H : Matrix N.C I I)
    (hH : IsMatrixOver N E H), adjoint H = H → IsInvertible H → IsTotallyDefinite H →
    ∀ (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C I I),
      IsArchimedeanFrame H (identity I) σ M →
    ∀ K, IsOpenCompactSubgroup N E H hH K →
    ∀ (W : Type) [Finite W] (ρ : Power (InfinitePlace N E) (unitary N I) → Matrix N.C W W),
      IsRepresentationOfPower ρ →
      ∃ (D : Type) (_ : Finite D) (e : D → Elem (adelicUnitaryGroup N E H hH) → Vec N.C W),
        (∀ d, IsAlgebraicAutomorphicForm H hH σ M K ρ (e d)) ∧
        ∀ f, IsAlgebraicAutomorphicForm H hH σ M K ρ f →
          ∃ c : D → N.C, ∀ g w, f g w = ∑ d, c d * e d g w

/-- **Finite dimension for gap `g`.** Let `E` be a CM field, `p, q ≥ 1`, `H` an invertible Hermitian matrix with
entries in `E` and signature `(p, q)` at every real place, `(σ, M)` an archimedean frame for `H` with model
`J = diag(1, …, 1, −1, …, −1)`, and `K` an open compact subgroup of `G(𝔸_{F,f})`. At every real place `τ` let `a_τ`,
`b_τ` be dominant weights satisfying the gap condition with gap `g p q`, and `A_τ`, `B_τ` irreducible representations of
`U(p)` and `U(q)` with highest weights `a_τ` and `b_τ`. Then there are finitely many automorphic forms `e_d` of level
`K` and archimedean type `(a, b, A, B)` such that every such form is `∑_d c_d e_d` for some complex numbers `c_d`. -/
noncomputable def AutomorphicFormsFiniteDimensionalForGap (gap : ∀ N : NumberSystem, N.Z → N.Z → N.Z) : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)]
    [Finite (Index N (p + q))], 0 < p → 0 < q →
    ∀ (H : Matrix N.C (Idx N p q) (Idx N p q)) (hH : IsMatrixOver N E H), adjoint H = H → IsInvertible H →
      HasSignature p q H →
    ∀ (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C (Idx N p q) (Idx N p q)),
      IsArchimedeanFrame H (signMatrix N p q) σ M →
    ∀ K, IsOpenCompactSubgroup N E H hH K →
    ∀ (a : InfinitePlace N E → Weight N p) (b : InfinitePlace N E → Weight N q),
      (∀ τ, IsDominant (a τ) ∧ IsDominant (b τ)) → (∀ τ, HasGap (gap N p q) (a τ) (b τ)) →
    ∀ (JA JB : InfinitePlace N E → Type) [∀ τ, Finite (JA τ)] [∀ τ, Finite (JB τ)]
      (A : (τ : InfinitePlace N E) → Un N p → Matrix N.C (JA τ) (JA τ))
      (B : (τ : InfinitePlace N E) → Un N q → Matrix N.C (JB τ) (JB τ)) (hA : ∀ τ, IsRepresentationOfUn (A τ))
      (hB : ∀ τ, IsRepresentationOfUn (B τ)),
      (∀ τ, IsIrreducible N (A τ) ∧ HasHighestWeight (A τ) (hA τ) (a τ)) →
      (∀ τ, IsIrreducible N (B τ) ∧ HasHighestWeight (B τ) (hB τ) (b τ)) →
    ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q)),
      ∃ (D : Type) (_ : Finite D)
        (e : D → Elem (adelicUnitaryGroup N E H hH) → Power (InfinitePlace N E) (unitaryPQ N p q) →
          Vec N.C (Fibre JA JB)),
        (∀ d, IsAutomorphicForm H hH σ M K hG hc hR a b A B (e d)) ∧
        ∀ f, IsAutomorphicForm H hH σ M K hG hc hR a b A B f →
          ∃ c : D → N.C, ∀ g x i, f g x i = ∑ d, c d * e d g x i

/-- **Finite dimension of the invariant functions, for gap `g`.** Under the assumptions of
`AutomorphicFormsFiniteDimensionalForGap g`, for every `g₀ ∈ G(𝔸_{F,f})` the bounded functions of archimedean type
invariant under the arithmetic subgroup `Γ(g₀, K)` form a finite-dimensional space: finitely many of them span it. -/
noncomputable def InvariantFunctionsFiniteDimensionalForGap (gap : ∀ N : NumberSystem, N.Z → N.Z → N.Z) : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)]
    [Finite (Index N (p + q))], 0 < p → 0 < q →
    ∀ (H : Matrix N.C (Idx N p q) (Idx N p q)) (hH : IsMatrixOver N E H), adjoint H = H → IsInvertible H →
      HasSignature p q H →
    ∀ (σ : InfinitePlace N E → N.C → N.C) (M : InfinitePlace N E → Matrix N.C (Idx N p q) (Idx N p q)),
      IsArchimedeanFrame H (signMatrix N p q) σ M →
    ∀ K, IsOpenCompactSubgroup N E H hH K →
    ∀ (a : InfinitePlace N E → Weight N p) (b : InfinitePlace N E → Weight N q),
      (∀ τ, IsDominant (a τ) ∧ IsDominant (b τ)) → (∀ τ, HasGap (gap N p q) (a τ) (b τ)) →
    ∀ (JA JB : InfinitePlace N E → Type) [∀ τ, Finite (JA τ)] [∀ τ, Finite (JB τ)]
      (A : (τ : InfinitePlace N E) → Un N p → Matrix N.C (JA τ) (JA τ))
      (B : (τ : InfinitePlace N E) → Un N q → Matrix N.C (JB τ) (JB τ)) (hA : ∀ τ, IsRepresentationOfUn (A τ))
      (hB : ∀ τ, IsRepresentationOfUn (B τ)),
      (∀ τ, IsIrreducible N (A τ) ∧ HasHighestWeight (A τ) (hA τ) (a τ)) →
      (∀ τ, IsIrreducible N (B τ) ∧ HasHighestWeight (B τ) (hB τ) (b τ)) →
    ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q)),
    ∀ g₀ : Elem (adelicUnitaryGroup N E H hH),
      ∃ (D : Type) (_ : Finite D) (e : D → Power (InfinitePlace N E) (unitaryPQ N p q) → Vec N.C (Fibre JA JB)),
        (∀ d, IsInvariantBoundedFunction (arithmeticSubgroup H hH σ M K g₀) hG hc hR a b A B (e d)) ∧
        ∀ f, IsInvariantBoundedFunction (arithmeticSubgroup H hH σ M K g₀) hG hc hR a b A B f →
          ∃ c : D → N.C, ∀ x i, f x i = ∑ d, c d * e d x i

/-- **The reduction to arithmetic subgroups.** For every gap `g`: if the invariant functions are finite-dimensional
for every arithmetic subgroup `Γ(g₀, K)` (with gap `g` at every place), then so are the automorphic forms of every
level and type. (There are finitely many double cosets `G(F) r_d K`, by the book `FiniteAdeles`; an automorphic form
`Φ` is determined by the functions `Φ(r_d)`, each invariant under `Γ(r_d, K)`, and depends linearly on them.) -/
noncomputable def FiniteDimensionReduction : Prop :=
  ∀ gap : ∀ N : NumberSystem, N.Z → N.Z → N.Z,
    InvariantFunctionsFiniteDimensionalForGap gap → AutomorphicFormsFiniteDimensionalForGap gap

/-! ## Conjectures -/

/-- **The invariant functions are finite-dimensional, for the gap `2000 n³`** at every real place, `n = p + q` (the
gap `reproducingGap` of the book `DiscreteSeries`). A conjecture of this book; with the claim
`FiniteDimensionReduction` it gives finite dimension of the automorphic forms. -/
noncomputable def InvariantFunctionsFiniteDimensional : Prop := InvariantFunctionsFiniteDimensionalForGap reproducingGap

/-- **The invariant functions are finite-dimensional for every discrete series**: the smallest gap, `2`, at every
real place. -/
noncomputable def InvariantFunctionsFiniteDimensionalForEveryDiscreteSeries : Prop :=
  InvariantFunctionsFiniteDimensionalForGap smallestGap

end

/-- What this book claims and does not prove: frames exist, and every
rational point has exactly one archimedean image; the automorphic forms of a given level and type, and the algebraic
automorphic forms of a given level and weight, form vector spaces; and the algebraic automorphic forms of a given
level form a finite-dimensional space; and the reduction of the finite dimension of the automorphic forms to that of
the invariant functions. It includes the claims of the books `FiniteAdeles` and `ArchimedeanDiscreteSeries`. -/
class Claims : Prop extends automorphicForms1 : TheoryLayer.AutomorphicForms.Claims1 where
  archimedeanFrameExists : ArchimedeanFrameExists
  archimedeanImageExistsUnique : ArchimedeanImageExistsUnique
  definiteImageExistsUnique : DefiniteImageExistsUnique
  automorphicFormsSubspace : AutomorphicFormsSubspace
  algebraicFormsSubspace : AlgebraicFormsSubspace
  algebraicFormsFiniteDimensional : AlgebraicFormsFiniteDimensional
  finiteDimensionReduction : FiniteDimensionReduction

/-- What this book conjectures: finite dimension of the bounded functions of archimedean type invariant under an
arithmetic subgroup, for the gap `2000 n³` and for the smallest gap, `2`, at every real place. Not part of the claims.
With the claim `FiniteDimensionReduction` they give finite dimension of the automorphic forms. -/
structure Conjectures [TheoryLayer.AutomorphicForms.Claims1] : Prop where
  invariantFunctionsFiniteDimensional : InvariantFunctionsFiniteDimensional
  invariantFunctionsFiniteDimensionalForEveryDiscreteSeries : InvariantFunctionsFiniteDimensionalForEveryDiscreteSeries

end TheoryLayer.AutomorphicForms
