import TheoryLayer.Books.NumberFields
import TheoryLayer.Books.Rings

/-!
# Book: finite adeles and adelic unitary groups

This book builds on the earlier books and imports nothing else. **It assumes the claims of the books `NumberFields` and
`Rings`.** It provides the ring `𝔸_{E,f}` of finite adeles of a number field `E`, matrices over it, the adelic unitary
group of a Hermitian matrix, and its open compact subgroups. There are no completions `E_v` and no topology: the finite
adeles are built as an inverse limit, and open compact subgroups are described by two properties of their elements.

Let `E` be a number field with ring of integers `O_E`. A *modulus* is an integer `n ≥ 1`.

* **Residue classes.** A residue class of `E` modulo `n O_E` is a set `a + n O_E` with `a ∈ E`: an element of the
  quotient `E / n O_E`, given as a subset of `ℂ`.
* **Finite adeles.** A finite adele `x` is a family of residue classes `x n` of `E` modulo `n O_E`, one for every
  modulus `n`, which are compatible: `x m ⊆ x n` whenever `n` divides `m`. These families form the inverse limit
  `lim_n E / n O_E`. They are exactly the finite adeles in the usual sense, the elements of the restricted product of
  the completions `E_v` with respect to their rings of integers `O_v`, with `Ô_E = ∏_v O_v`. Indeed, for every `n`,
  `E ∩ n Ô_E = n O_E` and `E + n Ô_E = 𝔸_{E,f}` (`E` is dense in `𝔸_{E,f}`), so that `E / n O_E = 𝔸_{E,f} / n Ô_E`.
  An adele `a` gives the family of residue classes `x n = E ∩ (a + n Ô_E)`. Conversely, for a family `x`, the closures
  `a_n + n Ô_E` of the residue classes `x n` in `𝔸_{E,f}` are compact, they decrease along the moduli `1, 2!, 3!, …`,
  and their sizes shrink to `0` (the sets `n Ô_E` have only `0` in common): they have exactly one common point `a`, and
  `x n = E ∩ (a + n Ô_E)` for every `n`. This correspondence respects the operations below.
* **Integral adeles** `Ô_E`: the `x` with `x 1 = O_E`; equivalently, all residue classes `x n` consist of algebraic
  integers. `x ≡ y (mod n Ô_E)` means `x n = y n`.
* **The operations.** `x + y` is the adele whose residue class modulo `n` contains `a + b` for `a ∈ x n`, `b ∈ y n`;
  likewise for `-x`. The product is subtler: the elements of `x n` have denominators, so the products `a b` with
  `a ∈ x n`, `b ∈ y n` need not lie in one residue class modulo `n O_E`. But they do for `a ∈ x m`, `b ∈ y m` when `m` is
  a multiple of a suitable `M` (`M = n D` if `D a ∈ O_E` for all `a ∈ x 1` and all `a ∈ y 1`); `(x y) n` is that
  class. Each operation is described by a property, and the first claims say that exactly one adele has it.
* **The diagonal embedding** `E → 𝔸_{E,f}`: `z ↦ (n ↦ z + n O_E)`. The zero and the unit of `𝔸_{E,f}` are the images of
  `0` and `1`.
* **Complex conjugation** on the finite adeles of a CM field `E`: the conjugate of `x` has the residue classes
  `conj (x n)`.
* **Matrices** over `𝔸_{E,f}`, with the product of the book `Rings`.
* **The unitary groups.** Let `E` be a CM field, `F = E⁺` its totally real fixed field, and `H` a Hermitian matrix with
  entries in `E`, indexed by a finite set `I`; `G = U(H)` is a unitary group over `F`.
  - The adelic group `G(𝔸_{F,f})` (also written `G_f`) is the set of invertible matrices `g` over `𝔸_{E,f}` with
    `g* H g = H`, where `g*` is the conjugate transpose of `g` for the conjugation of `𝔸_{E,f}`, and `H` is mapped
    to `𝔸_{E,f}` entry by entry. (This is `G(𝔸_{F,f})` because `𝔸_{E,f} = E ⊗_F 𝔸_{F,f}`.)
  - The rational points `G(F)`: the invertible complex matrices `γ` with entries in `E` and `γ* H γ = H`, and their
    diagonal image in `G(𝔸_{F,f})`.
  - The principal congruence subgroup `K(n)`: the `g ∈ G(𝔸_{F,f})` with `g` and `g⁻¹` integral and `g ≡ 1 (mod n)`.
  - An open compact subgroup `K`: a subgroup of `G(𝔸_{F,f})` which contains some `K(n)` and whose elements have
    bounded denominators (`k g` integral for one integer `k ≥ 1` and all `g ∈ K`). For the topology of
    `G(𝔸_{F,f})` the `K(n)` form a basis of neighbourhoods of `1`, so the first property says that `K` is open; an
    open subgroup is closed, so the second says that `K` is compact.

The claims come in three steps. **First:** the residue classes of an element of `E` form a finite adele; the sum, the
negative and the product of finite adeles exist and are unique; the conjugate of a finite adele of a CM field is a
finite adele. The book then defines the diagonal embedding, the operations and the conjugation. **Second:** the finite
adeles form a commutative ring. The book then defines the unitary groups and their subgroups. **Last:** the diagonal
embedding is an injective ring homomorphism; the adelic unitary group is a group and contains the diagonal image of the
rational points; principal congruence subgroups are open compact subgroups; and, for a non-degenerate Hermitian
matrix, the double coset space `G(F) \ G(𝔸_{F,f}) / K` is finite for every open compact subgroup `K` (Borel's
finiteness theorem).
-/

namespace TheoryLayer.FiniteAdeles

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.UnitaryGroup
open TheoryLayer.Arithmetic
open TheoryLayer.AlgebraicNumbers
open TheoryLayer.NumberFields
open TheoryLayer.Rings

/-! **The assumptions of this book**: the claims of the books `Fields` and `Arithmetic` hold for the definitions of
the first part; the further claims are assumed where they are needed. -/
section

variable [Fields.Claims] [Arithmetic.Claims1] (N : NumberSystem) (E : Subset N.C)

/-! ## Residue classes -/

/-- **A modulus**: an integer `n ≥ 1`. -/
noncomputable abbrev Modulus : Type := Elem fun n : N.Z => 0 < n

/-- **The residue class** `a + n O_E`: the complex numbers `a + n b` with `b` in the ring of integers `O_E`. -/
noncomputable def coset (a : N.C) (n : N.Z) : Subset N.C := fun z => ∃ b, b ∈ integers N E ∧ z = a + toC N n * b

/-- **`C` is a residue class of `E` modulo `n O_E`**: `C = a + n O_E` for some `a ∈ E`. -/
noncomputable def IsCoset (n : N.Z) (C : Subset N.C) : Prop := ∃ a, a ∈ E ∧ C = coset N E a n

/-! ## Finite adeles -/

/-- **`x` is a finite adele of `E`**: a family of residue classes `x n` of `E` modulo `n O_E`, one for each modulus
`n`, which are compatible: `x m ⊆ x n` whenever `n` divides `m`. -/
noncomputable def IsFiniteAdele (x : Modulus N → Subset N.C) : Prop :=
  (∀ n : Modulus N, IsCoset N E n.val (x n)) ∧
    ∀ n m : Modulus N, Divides N n.val m.val → Included (x m) (x n)

/-- **The finite adeles** `𝔸_{E,f}` of `E`. -/
noncomputable abbrev FiniteAdele : Type := Elem (IsFiniteAdele N E)

/-- **`x` is integral**, `x ∈ Ô_E`: every residue class `x n` consists of algebraic integers. (Equivalently,
`x 1 = O_E`: the residue classes `x n` are contained in `x 1`, a residue class modulo `O_E`.) -/
noncomputable def IsIntegralAdele (x : FiniteAdele N E) : Prop := ∀ n : Modulus N, Included (x.val n) (integers N E)

/-- **`k x` is integral**, for an integer `k`: `k a ∈ O_E` for every `a` in every residue class `x n`. -/
noncomputable def HasDenominator (k : N.Z) (x : FiniteAdele N E) : Prop :=
  ∀ (n : Modulus N) (a : N.C), a ∈ x.val n → toC N k * a ∈ integers N E

/-- **`x ≡ y (mod n Ô_E)`**: `x` and `y` have the same residue class modulo `n O_E`. -/
noncomputable def AdeleCongruent (n : Modulus N) (x y : FiniteAdele N E) : Prop := x.val n = y.val n

/-- **A matrix of finite adeles is integral**: all its entries are integral. -/
noncomputable def IsIntegralMatrix {I J : Type} (A : Matrix (FiniteAdele N E) I J) : Prop :=
  ∀ i j, IsIntegralAdele N E (A i j)

/-- **The complex matrix `A` has entries in `E`.** -/
noncomputable def IsMatrixOver {I J : Type} (A : Matrix N.C I J) : Prop := ∀ i j, A i j ∈ E

/-- **The rational points** `G(F)` of the unitary group of a complex matrix `H` indexed by a finite set `I`: the
invertible complex matrices `γ` with entries in `E` and `γ* H γ = H`, where `γ*` is the conjugate transpose. -/
noncomputable def unitaryGroupOver {I : Type} [Finite I] (H : Matrix N.C I I) : Subset (Matrix N.C I I) := fun γ =>
  IsMatrixOver N E γ ∧ IsInvertible γ ∧ product (adjoint γ) (product H γ) = H

/-! ## The ring operations, as properties -/

/-- **`s` is the sum `x + y`**: `a + b ∈ s n` whenever `a ∈ x n` and `b ∈ y n`. -/
noncomputable def IsAdeleSum (x y s : FiniteAdele N E) : Prop :=
  ∀ (n : Modulus N) (a b : N.C), a ∈ x.val n → b ∈ y.val n → a + b ∈ s.val n

/-- **`s` is the negative `-x`**: `-a ∈ s n` whenever `a ∈ x n`. -/
noncomputable def IsAdeleNeg (x s : FiniteAdele N E) : Prop :=
  ∀ (n : Modulus N) (a : N.C), a ∈ x.val n → -a ∈ s.val n

/-- **`p` is the product `x y`**: for every modulus `n` there is a modulus `M` such that `a b ∈ p n` whenever
`a ∈ x m` and `b ∈ y m` for a multiple `m` of `M`. (`M = n` does not suffice in general, since the elements of `x n`
and `y n` have denominators.) -/
noncomputable def IsAdeleProduct (x y p : FiniteAdele N E) : Prop :=
  ∀ n : Modulus N, ∃ M : Modulus N, ∀ m : Modulus N, Divides N M.val m.val →
    ∀ a b : N.C, a ∈ x.val m → b ∈ y.val m → a * b ∈ p.val n

end

/-! ## The first claims -/

section

variable [Fields.Claims] [Arithmetic.Claims1] (N : NumberSystem)

/-- **An element of `E` gives a finite adele**: for `z ∈ E` the residue classes `z + n O_E` are compatible. -/
noncomputable def AdeleOfIsAdele : Prop :=
  ∀ (E : Subset N.C) [NumberField N E] (z : N.C), z ∈ E → IsFiniteAdele N E (fun n => coset N E z n.val)

/-- The sum of two finite adeles exists and is unique. -/
noncomputable def AdeleSumExistsUnique : Prop :=
  ∀ (E : Subset N.C) [NumberField N E] (x y : FiniteAdele N E), ∃! s, IsAdeleSum N E x y s

/-- The negative of a finite adele exists and is unique. -/
noncomputable def AdeleNegExistsUnique : Prop :=
  ∀ (E : Subset N.C) [NumberField N E] (x : FiniteAdele N E), ∃! s, IsAdeleNeg N E x s

/-- The product of two finite adeles exists and is unique. -/
noncomputable def AdeleProductExistsUnique : Prop :=
  ∀ (E : Subset N.C) [NumberField N E] (x y : FiniteAdele N E), ∃! p, IsAdeleProduct N E x y p

/-- **The conjugate of a finite adele** of a CM field is a finite adele: the complex conjugates `conj (x n)` of its
residue classes are compatible residue classes. -/
noncomputable def ConjAdele : Prop :=
  ∀ (E : Subset N.C) [CMField N E] (x : FiniteAdele N E), IsFiniteAdele N E (fun n => image conj (x.val n))

end

/-- **The first claims of this book.** They include the claims of the book `NumberFields`, which the book assumes. -/
class Claims1 : Prop extends numberFields : NumberFields.Claims where
  adeleOfIsAdele : ∀ N, AdeleOfIsAdele N
  adeleSumExistsUnique : ∀ N, AdeleSumExistsUnique N
  adeleNegExistsUnique : ∀ N, AdeleNegExistsUnique N
  adeleProductExistsUnique : ∀ N, AdeleProductExistsUnique N
  conjAdele : ∀ N, ConjAdele N

/-! ## The operations

From here on the first claims are assumed. -/

section

variable [c : TheoryLayer.FiniteAdeles.Claims1] (N : NumberSystem) (E : Subset N.C) [hE : NumberField N E]

/-- **The diagonal embedding** `E → 𝔸_{E,f}`: an element `z` of `E` as the finite adele `n ↦ z + n O_E`. -/
noncomputable def adeleOf (z : N.C)
    (hz : z ∈ E) : FiniteAdele N E := ⟨fun n => coset N E z n.val, c.adeleOfIsAdele N E z hz⟩

/-- **The matrix `A` with entries in `E`** as a matrix of finite adeles, entry by entry. -/
noncomputable def adelicMatrix {I J : Type} (A : Matrix N.C I J) (hA : IsMatrixOver N E A) : Matrix
    (FiniteAdele N E) I J :=
  fun i j => adeleOf N E (A i j) (hA i j)

/-- **The arithmetic of the finite adeles**: `0` and `1` are the images of `0` and `1` of `E`; `x + y`, `-x` and
`x y` are the adeles described by `IsAdeleSum`, `IsAdeleNeg` and `IsAdeleProduct`. -/
noncomputable instance : Arithmetic (FiniteAdele N E) where
  zero := adeleOf N E 0 hE.isNumberField.isSubfield.zero_mem
  one := adeleOf N E 1 hE.isNumberField.isSubfield.one_mem
  add x y := the (c.adeleSumExistsUnique N E x y)
  neg x := the (c.adeleNegExistsUnique N E x)
  mul x y := the (c.adeleProductExistsUnique N E x y)

end

section

variable [c : TheoryLayer.FiniteAdeles.Claims1] (N : NumberSystem) (E : Subset N.C) [CMField N E]

/-- **Complex conjugation on the finite adeles** of a CM field `E`: the residue classes of the conjugate `x̄` are the
complex conjugates `conj (x n)` of those of `x`. -/
noncomputable def adeleConj (x : FiniteAdele N E) : FiniteAdele N E := ⟨fun n => image conj
    (x.val n), c.conjAdele N E x⟩

/-- **The adjoint** `g*` of a matrix of finite adeles of a CM field, the conjugate transpose:
`g* j i = conj (g i j)`. -/
noncomputable def adelicAdjoint {I J : Type} (g : Matrix (FiniteAdele N E) I J) : Matrix (FiniteAdele N E) J I :=
  fun j i => adeleConj N E (g i j)

end

/-! ## The second claim -/

/-- **The finite adeles form a commutative ring.** -/
noncomputable def AdelesCommRing [TheoryLayer.FiniteAdeles.Claims1] (N : NumberSystem) : Prop :=
  ∀ (E : Subset N.C) [NumberField N E], IsCommRing (FiniteAdele N E)

/-- **The second claim of this book.** It includes the first claims. -/
class Claims2 : Prop extends finiteAdeles1 : TheoryLayer.FiniteAdeles.Claims1 where
  adelesCommRing : ∀ N, AdelesCommRing N

/-- The finite adeles of a number field are a commutative ring. This states the second claim; it chooses nothing. -/
noncomputable instance [c : TheoryLayer.FiniteAdeles.Claims2] {N : NumberSystem} {E : Subset N.C} [NumberField N E] :
    CommRing (FiniteAdele N E) :=
  ⟨c.adelesCommRing N E⟩

/-! ## The unitary groups

From here on the second claim and the first claim of the book `Rings` (finite sums) are assumed. Here `E` is a CM
field, `I` a finite set, and `H` a complex matrix indexed by `I` with entries in `E` (the fact `hH`); in the claims
`H` is Hermitian and invertible. -/

section

variable [TheoryLayer.FiniteAdeles.Claims2] [Rings.Claims1] (N : NumberSystem) (E : Subset N.C) [CMField N E]
  {I : Type} [Finite I] (H : Matrix N.C I I) (hH : IsMatrixOver N E H)

/-- **The adelic unitary group** `G(𝔸_{F,f})` of `H`: the invertible matrices `g` of finite adeles with
`g* H g = H`, where `H` is taken entry by entry as a matrix of finite adeles. -/
noncomputable def adelicUnitaryGroup : Subset (Matrix (FiniteAdele N E) I I) := fun g =>
  IsRingInvertible g ∧
    ringProduct (adelicAdjoint N E g) (ringProduct (adelicMatrix N E H hH) g) = adelicMatrix N E H hH

/-- **The principal congruence subgroup** `K(n)` of level `n`: the `g ∈ G(𝔸_{F,f})` such that `g` and its inverse
are integral and `g ≡ 1 (mod n Ô_E)` entry by entry. -/
noncomputable def principalCongruence (n : Modulus N) : Subset (Matrix (FiniteAdele N E) I I) := fun g =>
  g ∈ adelicUnitaryGroup N E H hH ∧ IsIntegralMatrix N E g ∧ (∃ h, IsRingInverse g h ∧ IsIntegralMatrix N E h) ∧
    ∀ i j, AdeleCongruent N E n (g i j) (ringIdentity I i j)

/-- **`K` is an open compact subgroup** of `G(𝔸_{F,f})`: a subgroup which contains a principal congruence subgroup
(so it is open), and whose elements have bounded denominators: `k g` is integral for one integer `k ≥ 1` and every
`g ∈ K` (so it is compact). Since `K` is a group, the inverses `g⁻¹` then have the same bound. -/
structure IsOpenCompactSubgroup (K : Subset (Matrix (FiniteAdele N E) I I)) : Prop where
  subset : Included K (adelicUnitaryGroup N E H hH)
  isGroup : IsRingMatrixGroup K
  isOpen : ∃ n : Modulus N, Included (principalCongruence N E H hH n) K
  isBounded : ∃ k : Modulus N, ∀ g, g ∈ K → ∀ i j, HasDenominator N E k.val (g i j)

end

/-! ## The last claims -/

/-- **The diagonal embedding is an injective ring homomorphism** `E → 𝔸_{E,f}`: `z ↦ (n ↦ z + n O_E)` is injective
and maps sums to sums and products to products. -/
noncomputable def AdeleOfRingHom [TheoryLayer.FiniteAdeles.Claims1] (N : NumberSystem) : Prop :=
  ∀ (E : Subset N.C) [NumberField N E] (z w : N.C) (hz : z ∈ E) (hw : w ∈ E),
    (adeleOf N E z hz = adeleOf N E w hw → z = w) ∧
    (∀ hs : z + w ∈ E, adeleOf N E (z + w) hs = adeleOf N E z hz + adeleOf N E w hw) ∧
    ∀ hp : z * w ∈ E, adeleOf N E (z * w) hp = adeleOf N E z hz * adeleOf N E w hw

section

variable [TheoryLayer.FiniteAdeles.Claims2] [Rings.Claims1] (N : NumberSystem)

/-- **The adelic unitary group is a group**, for every matrix `H` with entries in a CM field `E`. -/
noncomputable def AdelicGroup : Prop :=
  ∀ (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H : Matrix N.C I I) (hH : IsMatrixOver N E H),
    IsRingMatrixGroup (adelicUnitaryGroup N E H hH)

/-- **The adelic unitary group contains the rational points**: the diagonal image of every `γ ∈ G(F)` lies in
`G(𝔸_{F,f})`. (`hγ.1` is the fact that `γ` has entries in `E`.) -/
noncomputable def RationalPointsAdelic : Prop :=
  ∀ (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H : Matrix N.C I I) (hH : IsMatrixOver N E H)
    (γ : Matrix N.C I I) (hγ : γ ∈ unitaryGroupOver N E H),
    adelicMatrix N E γ hγ.1 ∈ adelicUnitaryGroup N E H hH

/-- **Principal congruence subgroups are open compact subgroups.** -/
noncomputable def PrincipalCongruenceOpenCompact : Prop :=
  ∀ (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H : Matrix N.C I I) (hH : IsMatrixOver N E H)
    (n : Modulus N), IsOpenCompactSubgroup N E H hH (principalCongruence N E H hH n)

/-- **Finiteness of the double cosets** `G(F) \ G(𝔸_{F,f}) / K`: for a CM field `E`, an invertible Hermitian matrix
`H` with entries in `E` and an open compact subgroup `K`, there are finitely many `r_d ∈ G(𝔸_{F,f})` such that every
`g ∈ G(𝔸_{F,f})` is `γ r_d k` for some `d`, some rational point `γ ∈ G(F)` and some `k ∈ K`. -/
noncomputable def DoubleCosetsFinite : Prop :=
  ∀ (E : Subset N.C) [CMField N E] (I : Type) [Finite I] (H : Matrix N.C I I) (hH : IsMatrixOver N E H),
    adjoint H = H → IsInvertible H → ∀ K, IsOpenCompactSubgroup N E H hH K →
    ∃ (D : Type) (_ : Finite D) (r : D → Matrix (FiniteAdele N E) I I),
      (∀ d, r d ∈ adelicUnitaryGroup N E H hH) ∧
      ∀ g, g ∈ adelicUnitaryGroup N E H hH →
        ∃ (d : D) (γ : Matrix N.C I I) (hγ : γ ∈ unitaryGroupOver N E H) (k : Matrix (FiniteAdele N E) I I),
          k ∈ K ∧ g = ringProduct (adelicMatrix N E γ hγ.1) (ringProduct (r d) k)

end

/-- What this book claims and does not prove, in every number system: the first and second claims, and the claims
about the unitary groups. It includes the claims of the book `Rings`, which the book assumes. -/
class Claims : Prop extends finiteAdeles2 : TheoryLayer.FiniteAdeles.Claims2, rings : Rings.Claims where
  adeleOfRingHom : ∀ N, AdeleOfRingHom N
  adelicGroup : ∀ N, AdelicGroup N
  rationalPointsAdelic : ∀ N, RationalPointsAdelic N
  principalCongruenceOpenCompact : ∀ N, PrincipalCongruenceOpenCompact N
  doubleCosetsFinite : ∀ N, DoubleCosetsFinite N

end TheoryLayer.FiniteAdeles
