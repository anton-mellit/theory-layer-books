import TheoryLayer.Books.AlgebraicNumbers

/-!
# Book: number fields

This book builds on the earlier books and imports nothing else. **It assumes the claims of the book
`AlgebraicNumbers`** (and with them those of `Fields` and `Arithmetic`).

Number fields are subfields of the complex numbers `ℂ` of a number system.

* **Number fields.** A subfield `E` of `ℂ` (containing `0` and `1`, closed under `+`, `-`, `*` and inverses) is a
  number field if it is spanned over `ℚ` by finitely many of its elements: every element of `E` is a combination of
  them with rational coefficients. Its **degree** `[E : ℚ]` is the number of elements of a basis of `E` over `ℚ`.
* **Algebraic integers**: the roots `z` of monic polynomials with integer coefficients, `zᵈ = c₀ + c₁ z + … +
  c_{d−1} z^{d−1}` with `d ≥ 1` and integers `cₖ`. **The ring of integers** `O_E` of `E` consists of the algebraic
  integers in `E`.
* **Totally real and CM fields.** `F` is totally real if every automorphism of `ℂ` maps `F` into the real numbers.
  `E` is a CM field if it is stable under complex conjugation `z ↦ z̄`, not fixed pointwise by it, and
  `σ(z̄) = conj(σ z)` for every automorphism `σ` of `ℂ` and every `z ∈ E`. Its **fixed field** `E⁺` consists of the
  `z ∈ E` with `z̄ = z`. (For a subfield of `ℂ` this is the usual notion: `E` is a totally imaginary quadratic
  extension of the totally real field `E⁺`. The claims below say that `E⁺` is totally real, of half the degree.)
* **Real places.** A real place of `F` is a ring homomorphism `τ : F → ℝ`, a function on `F` only; the claims say that
  it is the restriction of an automorphism of `ℂ` and count the real places of a totally real field.

The claims: the ring of integers of a number field is a ring containing the integers, and that of a CM field is stable
under complex conjugation; the degree of a number field exists and is unique; the fixed field of a CM field `E` is
totally real, of half the degree of `E`; every real place of a number field is the restriction of an automorphism of
`ℂ`; and a totally real field has as many real places as its degree. Assuming them, the book defines the degree.
-/

namespace TheoryLayer.NumberFields

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.UnitaryGroup
open TheoryLayer.AlgebraicNumbers

/-! **The assumptions of this book**: the claims of the books `Fields` and `Arithmetic` hold (those of
`AlgebraicNumbers` are only collected in the claims at the end). -/
section

variable [Fields.Claims] [Arithmetic.Claims1] (N : NumberSystem)

/-! ## Number fields -/

/-- **`E` is a subfield of `ℂ`**: it contains `0` and `1` and is closed under sums, negatives, products and
inverses. -/
structure IsSubfield (E : Subset N.C) : Prop where
  zero_mem : 0 ∈ E
  one_mem : 1 ∈ E
  add_mem : ∀ z w, z ∈ E → w ∈ E → z + w ∈ E
  neg_mem : ∀ z, z ∈ E → -z ∈ E
  mul_mem : ∀ z w, z ∈ E → w ∈ E → z * w ∈ E
  inv_mem : ∀ z w, z ∈ E → z * w = 1 → w ∈ E

/-- **`E` is a number field**: a subfield of `ℂ` spanned over `ℚ` by finitely many of its elements `eᵢ`, that is, every
element of `E` is `∑ᵢ cᵢ eᵢ` for some rational numbers `cᵢ`. -/
structure IsNumberField (E : Subset N.C) : Prop where
  isSubfield : IsSubfield N E
  finitelySpanned : ∃ (I : Type) (_ : Finite I) (e : I → N.C), (∀ i, e i ∈ E) ∧
    ∀ z, z ∈ E → ∃ c : I → N.C, (∀ i, IsRational N (c i)) ∧ z = ∑ i, c i * e i

/-- **A number field**: a subset `E` of `ℂ` which satisfies `IsNumberField`. One writes
`variable (E : Subset N.C) [NumberField N E]` for "let `E` be a number field". -/
class NumberField (E : Subset N.C) : Prop where
  isNumberField : IsNumberField N E

/-- **`e` is a basis of `E` over `ℚ`**: the `eᵢ` lie in `E`, and every element of `E` is `∑ᵢ cᵢ eᵢ` for exactly one
family of rational numbers `cᵢ`. -/
noncomputable def IsRationalBasis (E : Subset N.C) {I : Type} [Finite I] (e : I → N.C) : Prop :=
  (∀ i, e i ∈ E) ∧ ∀ z, z ∈ E → ∃! c : I → N.C, (∀ i, IsRational N (c i)) ∧ z = ∑ i, c i * e i

/-- **`E` has degree `n`** over `ℚ`: it has a basis over `ℚ` with `n` elements. -/
noncomputable def IsDegree (E : Subset N.C) (n : N.Z) : Prop :=
  ∃ (I : Type) (_ : Finite I) (e : I → N.C), IsRationalBasis N E e ∧ HasSize N I n

/-! ## Algebraic integers -/

/-- **`z` is an algebraic integer**: `zᵈ = c₀ + c₁ z + … + c_{d−1} z^{d−1}` for an integer `d ≥ 1` and integers
`cₖ`; that is, `z` is a root of the monic polynomial `Xᵈ − c_{d−1} X^{d−1} − … − c₀` with integer coefficients.
Here `q k = zᵏ`. -/
noncomputable def IsAlgebraicInteger (z : N.C) : Prop :=
  ∃ (d : N.Z) (c : N.Z → N.Z) (q : N.Z → N.C), IsNatPowers N z q ∧ 0 < d ∧
    q d = sum (fun k : Elem (Interval N 0 (d - 1)) => toC N (c k.val) * q k.val)

/-- **The ring of integers** `O_E` of `E`: the algebraic integers which lie in `E`. -/
noncomputable def integers (E : Subset N.C) : Subset N.C := fun z => z ∈ E ∧ IsAlgebraicInteger N z

/-! ## Totally real and CM fields -/

/-- **`F` is totally real**: a number field which every automorphism `σ` of `ℂ` maps into the real numbers:
`σ z` has imaginary part `0` for every `z ∈ F`. -/
noncomputable def IsTotallyReal (F : Subset N.C) : Prop :=
  IsNumberField N F ∧ ∀ σ, IsAutomorphism N σ → ∀ z, z ∈ F → (σ z).im = 0

/-- **`E` is a CM field**: a number field which is stable under complex conjugation and not fixed pointwise by it,
and on which complex conjugation commutes with every automorphism `σ` of `ℂ`: `σ(z̄) = conj(σ z)` for `z ∈ E`. -/
structure IsCMField (E : Subset N.C) : Prop where
  isNumberField : IsNumberField N E
  conj_mem : ∀ z, z ∈ E → conj z ∈ E
  conj_ne : ∃ z, z ∈ E ∧ ¬ conj z = z
  conj_comm : ∀ σ, IsAutomorphism N σ → ∀ z, z ∈ E → σ (conj z) = conj (σ z)

/-- **A CM field**: a subset `E` of `ℂ` which satisfies `IsCMField`. One writes
`variable (E : Subset N.C) [CMField N E]` for "let `E` be a CM field". -/
class CMField (E : Subset N.C) : Prop where
  isCMField : IsCMField N E

/-- A CM field is a number field. This states a fact contained in the definition; it chooses nothing. -/
noncomputable instance {E : Subset N.C} [h : CMField N E] : NumberField N E := ⟨h.isCMField.isNumberField⟩

/-- **The fixed field** `E⁺` of `E`: the `z ∈ E` with `z̄ = z`. For a CM field `E` it is the maximal totally real
subfield of `E`. -/
noncomputable def fixedField (E : Subset N.C) : Subset N.C := fun z => z ∈ E ∧ conj z = z

/-! ## Real places -/

/-- **`τ` is a real place of `F`**: a ring homomorphism from `F` to the real numbers, that is, `τ(1) = 1`,
`τ(a + b) = τ(a) + τ(b)` and `τ(a b) = τ(a) τ(b)` for `a`, `b` in `F`. It is a function on `F` only, so that two
automorphisms of `ℂ` which agree on `F` give the same place. -/
noncomputable def IsRealPlace (F : Subset N.C) (τ : Elem F → N.R) : Prop :=
  (∀ a : Elem F, a.val = 1 → τ a = 1) ∧
  (∀ a b s : Elem F, s.val = a.val + b.val → τ s = τ a + τ b) ∧
  ∀ a b p : Elem F, p.val = a.val * b.val → τ p = τ a * τ b

/-- **The real places** of `F`. -/
noncomputable abbrev RealPlace (F : Subset N.C) : Type := Elem (IsRealPlace N F)

/-! ## Claims -/

/-- **The ring of integers is a ring** containing the integers: for a number field `E`, every integer lies in `O_E`,
and `O_E` is closed under sums, negatives and products. -/
noncomputable def IntegersSubring : Prop :=
  ∀ E : Subset N.C, IsNumberField N E →
    (∀ n : N.Z, toC N n ∈ integers N E) ∧
    (∀ a b, a ∈ integers N E → b ∈ integers N E → a + b ∈ integers N E ∧ a * b ∈ integers N E) ∧
    ∀ a, a ∈ integers N E → -a ∈ integers N E

/-- The ring of integers of a CM field is stable under complex conjugation. -/
noncomputable def IntegersConj : Prop :=
  ∀ E : Subset N.C, IsCMField N E → ∀ a, a ∈ integers N E → conj a ∈ integers N E

/-- **The degree exists and is unique**: a number field has a basis over `ℚ`, and all its bases over `ℚ` have the
same number of elements. -/
noncomputable def DegreeExistsUnique : Prop := ∀ E : Subset N.C, IsNumberField N E → ∃! n, IsDegree N E n

/-- **The fixed field of a CM field** `E` is totally real, and `[E : ℚ] = 2 [E⁺ : ℚ]`. -/
noncomputable def FixedFieldTotallyReal : Prop :=
  ∀ E : Subset N.C, IsCMField N E →
    IsTotallyReal N (fixedField N E) ∧ ∀ n, IsDegree N (fixedField N E) n → IsDegree N E (n + n)

/-- **Every real place is the restriction of an automorphism of `ℂ`**: for a real place `τ` of a number field `F`
there is an automorphism `σ` of `ℂ` with `σ z = τ z` for every `z ∈ F`. -/
noncomputable def RealPlaceExtends : Prop :=
  ∀ (F : Subset N.C) (τ : Elem F → N.R), IsNumberField N F → IsRealPlace N F τ →
    ∃ σ, IsAutomorphism N σ ∧ ∀ z : Elem F, σ z.val = Complex.ofReal (τ z)

/-- **A number field has finitely many real places.** A real place is determined by the images of the elements of a
basis of `F` over `ℚ`, and each of them goes to a root of the minimal polynomial of that element, of which there are
finitely many. -/
noncomputable def RealPlacesFinite : Prop := ∀ F : Subset N.C, IsNumberField N F → IsFinite (RealPlace N F)

/-- **A totally real field has as many real places as its degree.** -/
noncomputable def RealPlacesCount : Prop :=
  ∀ (F : Subset N.C) (n : N.Z), IsTotallyReal N F → IsDegree N F n → HasSize N (RealPlace N F) n

end

/-- What this book claims and does not prove, in every number system. It includes the claims of the book
`AlgebraicNumbers`, which it assumes. -/
class Claims : Prop extends algebraicNumbers : AlgebraicNumbers.Claims where
  integersSubring : ∀ N, IntegersSubring N
  integersConj : ∀ N, IntegersConj N
  degreeExistsUnique : ∀ N, DegreeExistsUnique N
  fixedFieldTotallyReal : ∀ N, FixedFieldTotallyReal N
  realPlaceExtends : ∀ N, RealPlaceExtends N
  realPlacesFinite : ∀ N, RealPlacesFinite N
  realPlacesCount : ∀ N, RealPlacesCount N

/-! ## The degree; finiteness of the real places

From here on the claims of this book are assumed. -/

/-- The real places of a number field form a finite set. This states the claim `RealPlacesFinite`; it chooses
nothing. -/
noncomputable instance [c : TheoryLayer.NumberFields.Claims] {N : NumberSystem} {F : Subset N.C} [h : NumberField N F] :
    Finite (RealPlace N F) :=
  ⟨c.realPlacesFinite N F h.isNumberField⟩

/-- The fixed field of a CM field is a number field (it is totally real, by the claim `FixedFieldTotallyReal`). This
states that claim; it chooses nothing. -/
noncomputable instance [c : TheoryLayer.NumberFields.Claims] {N : NumberSystem} {E : Subset N.C} [h : CMField N E] :
    NumberField N (fixedField N E) :=
  ⟨(c.fixedFieldTotallyReal N E h.isCMField).1.1⟩

section

variable [c : TheoryLayer.NumberFields.Claims] (N : NumberSystem) (E : Subset N.C) [h : NumberField N E]

/-- **The degree** `[E : ℚ]` of a number field `E`: the number of elements of a basis of `E` over `ℚ`. -/
noncomputable def degree : N.Z := the (c.degreeExistsUnique N E h.isNumberField)

end

end TheoryLayer.NumberFields
