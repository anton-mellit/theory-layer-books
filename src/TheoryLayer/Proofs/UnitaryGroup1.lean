import Mathlib
import TheoryLayer.Books.UnitaryGroup
import TheoryLayer.Proofs.LinearAlgebra

/-!
# Proofs for the book `TheoryLayer.Books.UnitaryGroup`

Untrusted proof code. The book assumes the claims of the book `Fields`; the assumption is provided from their proofs
(the scoped instance `assumeFields`). The book's conjugation is a ring homomorphism, so the adjoint of a product is the
product of the adjoints in the opposite order; with Mathlib's `Matrix.mul_eq_one_comm` the invertible and the unitary
matrices are closed under products and inverses. A group structure is determined by its product (`group_ext`).
-/

noncomputable section

namespace TheoryLayer.Proofs.UnitaryGroup1

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included)
open TheoryLayer.LinearAlgebra (identity product IsInverse IsInvertible)
open TheoryLayer.Groups (IsGroup)
open TheoryLayer.UnitaryGroup (conj adjoint invertible unitary)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra

/-! ## Groups are determined by their product -/

/-- Two group structures on the same type with the same product are equal. -/
theorem group_ext {G : Type} (G₁ G₂ : TheoryLayer.Groups.Group G) (h : ∀ a b, G₁.mul a b = G₂.mul a b) : G₁ = G₂ := by
  obtain ⟨one₁, mul₁, inv₁, h₁⟩ := G₁
  obtain ⟨one₂, mul₂, inv₂, h₂⟩ := G₂
  have hmul : mul₁ = mul₂ := funext fun a => funext fun b => h a b
  subst hmul
  have hone : one₁ = one₂ := (h₂.mul_one one₁).symm.trans (h₁.one_mul one₂)
  subst hone
  have hinv : inv₁ = inv₂ := funext fun a =>
    calc inv₁ a = mul₁ (inv₁ a) one₁ := (h₁.mul_one _).symm
      _ = mul₁ (inv₁ a) (mul₁ a (inv₂ a)) := by rw [h₂.mul_inv]
      _ = mul₁ (mul₁ (inv₁ a) a) (inv₂ a) := (h₁.mul_assoc _ _ _).symm
      _ = mul₁ one₁ (inv₂ a) := by rw [h₁.inv_mul]
      _ = inv₂ a := h₁.one_mul _
  subst hinv
  rfl

/-! ## A set of square matrices closed under products and inverses is a group -/

section Generic

variable {K : Type} [TheoryLayer.Fields.Field K] {I : Type} [TheoryLayer.Sets.Finite I]

/-- `Matrix.of` of the book's product is Mathlib's product. -/
theorem of_product [Fintype I] (A B : I → I → K) :
    Matrix.of (product A B) = Matrix.of A * Matrix.of B := product_eq A B

/-- A set of square matrices which contains the identity, is closed under products, and has two-sided inverses, is a
group under the product of matrices. -/
@[reducible] noncomputable def groupOf (S : Subset (I → I → K)) (h1 : S (identity I))
    (hm : ∀ g h, S g → S h → S (product g h)) (inv : Elem S → Elem S)
    (hinv : ∀ g, product (inv g).val g.val = identity I ∧ product g.val (inv g).val = identity I) :
    TheoryLayer.Groups.Group (Elem S) where
  one := ⟨identity I, h1⟩
  mul g h := ⟨product g.val h.val, hm _ _ g.mem h.mem⟩
  inv := inv
  isGroup :=
    { mul_assoc := fun a b c => Elem.ext' (productAssociative K I I I I a.val b.val c.val)
      one_mul := fun a => Elem.ext' (identityNeutral K I I a.val).1
      mul_one := fun a => Elem.ext' (identityNeutral K I I a.val).2
      inv_mul := fun a => Elem.ext' (hinv a).1
      mul_inv := fun a => Elem.ext' (hinv a).2 }

/-- Existence and uniqueness of the group structure with the product of matrices, from `groupOf`. -/
theorem groupExistsUnique (S : Subset (I → I → K)) (h1 : S (identity I))
    (hm : ∀ g h, S g → S h → S (product g h)) (inv : Elem S → Elem S)
    (hinv : ∀ g, product (inv g).val g.val = identity I ∧ product g.val (inv g).val = identity I) :
    TheoryLayer.Logic.ExistsUnique fun G : TheoryLayer.Groups.Group (Elem S) => ∀ g h : Elem S, (G.mul g h).val = product g.val h.val :=
  ⟨groupOf S h1 hm inv hinv, fun _ _ => rfl, fun _ hG' =>
    group_ext _ _ fun a b => Elem.ext' (hG' a b)⟩

end Generic

/-! ## Conjugation and the adjoint -/

section Conj

variable {N : NumberSystem}

theorem conj_re (z : N.C) : (conj z).re = z.re := rfl
theorem conj_im (z : N.C) : (conj z).im = -z.im := rfl

theorem conj_conj (z : N.C) : conj (conj z) = z :=
  complex_ext rfl (by rw [conj_im, conj_im, neg_neg])

theorem conj_mul (z w : N.C) : conj (z * w) = conj z * conj w := by
  apply complex_ext
  · show (Arithmetic.mul z w).re = (Arithmetic.mul (conj z) (conj w)).re
    simp only [re_mul, conj_re, conj_im]; ring
  · show -(Arithmetic.mul z w).im = (Arithmetic.mul (conj z) (conj w)).im
    simp only [im_mul, conj_re, conj_im]; ring

theorem conj_add (z w : N.C) : conj (z + w) = conj z + conj w := by
  apply complex_ext
  · rfl
  · show -(Arithmetic.add z w).im = (Arithmetic.add (conj z) (conj w)).im
    simp only [im_add, conj_im]; ring

theorem conj_zero : conj (0 : N.C) = 0 :=
  complex_ext rfl (by show -(Arithmetic.zero : N.C).im = (Arithmetic.zero : N.C).im; rw [im_zero, neg_zero])

theorem conj_one : conj (1 : N.C) = 1 :=
  complex_ext rfl (by show -(Arithmetic.one : N.C).im = (Arithmetic.one : N.C).im; rw [im_one, neg_zero])

/-- The book's conjugation as a ring homomorphism of Mathlib. -/
def conjHom (N : NumberSystem) : N.C →+* N.C where
  toFun := conj
  map_one' := conj_one
  map_mul' := conj_mul
  map_zero' := conj_zero
  map_add' := conj_add

variable {I : Type}

theorem adjoint_apply (A : I → I → N.C) (i j : I) : adjoint A i j = conj (A j i) := rfl

/-- The adjoint of the adjoint is the matrix. -/
theorem adjoint_adjoint (A : I → I → N.C) : adjoint (adjoint A) = A := by
  funext i j; exact conj_conj _

/-- The adjoint of the identity matrix is the identity matrix. -/
theorem adjoint_identity (I : Type) : adjoint (identity I : I → I → N.C) = identity I := by
  classical
  rw [identity_eq]
  funext i j
  rw [adjoint_apply]
  by_cases h : i = j
  · subst h; simp [conj_one]
  · have h' : ¬ j = i := fun e => h e.symm
    simp [h, h', conj_zero]

/-- **The adjoint of a product**: `(A B)* = B* A*`. -/
theorem adjoint_product [TheoryLayer.Sets.Finite I] (A B : I → I → N.C) :
    adjoint (product A B) = product (adjoint B) (adjoint A) := by
  have := finite_of_finite I
  let := Fintype.ofFinite I
  funext i j
  rw [adjoint_apply, product_apply, product_apply]
  show conjHom N (∑ k, A j k * B k i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, mul_comm]; rfl

/-- The book's unitary matrices in terms of Mathlib's matrices. -/
theorem unitary_iff [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I] (g : I → I → N.C) :
    unitary N I g ↔ Matrix.of (adjoint g) * Matrix.of g = 1 := by
  unfold TheoryLayer.UnitaryGroup.unitary
  rw [product_eq, identity_eq_one]
  exact Iff.rfl

/-- For a unitary matrix `g`, also `g g* = 1`. -/
theorem unitary_mul_adjoint [TheoryLayer.Sets.Finite I] (g : I → I → N.C) (h : unitary N I g) :
    product g (adjoint g) = identity I := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  rw [product_eq, identity_eq_one]
  exact _root_.mul_eq_one_comm.1 ((unitary_iff g).1 h)

/-- The adjoint of a unitary matrix is its inverse. -/
theorem unitary_isInverse [TheoryLayer.Sets.Finite I] (g : I → I → N.C) (h : unitary N I g) :
    IsInverse g (adjoint g) :=
  ⟨unitary_mul_adjoint g h, h⟩

theorem unitary_identity [TheoryLayer.Sets.Finite I] : unitary N I (identity I) := by
  show product (adjoint (identity I)) (identity I) = identity I
  rw [adjoint_identity]
  exact (identityNeutral N.C I I (identity I)).1

theorem unitary_product [TheoryLayer.Sets.Finite I] (g h : I → I → N.C) (hg : unitary N I g)
    (hh : unitary N I h) : unitary N I (product g h) := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  rw [unitary_iff] at hg hh ⊢
  rw [adjoint_product, of_product, of_product, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of (adjoint g)), hg,
    Matrix.one_mul, hh]

theorem unitary_adjoint [TheoryLayer.Sets.Finite I] (g : I → I → N.C) (hg : unitary N I g) :
    unitary N I (adjoint g) := by
  show product (adjoint (adjoint g)) (adjoint g) = identity I
  rw [adjoint_adjoint]
  exact unitary_mul_adjoint g hg

theorem invertible_identity [TheoryLayer.Sets.Finite I] : invertible N I (identity I) :=
  ⟨identity I, (identityNeutral N.C I I (identity I)).1, (identityNeutral N.C I I (identity I)).1⟩

theorem invertible_product [TheoryLayer.Sets.Finite I] (g h : I → I → N.C) (hg : invertible N I g)
    (hh : invertible N I h) : invertible N I (product g h) := by
  classical
  have := finite_of_finite I
  let := Fintype.ofFinite I
  obtain ⟨g', hg'⟩ := hg
  obtain ⟨h', hh'⟩ := hh
  rw [isInverse_iff] at hg' hh'
  refine ⟨product h' g', ?_⟩
  rw [isInverse_iff, of_product, of_product]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of h), hh'.1, Matrix.one_mul, hg'.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of g'), hg'.2, Matrix.one_mul, hh'.2]

end Conj

/-! ## The claims -/

theorem invertibleGroupExistsUnique (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] :
    TheoryLayer.UnitaryGroup.InvertibleGroupExistsUnique N I :=
  groupExistsUnique (invertible N I) invertible_identity invertible_product
    (fun g => ⟨Classical.choose g.mem, g.val, (Classical.choose_spec g.mem).2, (Classical.choose_spec g.mem).1⟩)
    (fun g => ⟨(Classical.choose_spec g.mem).2, (Classical.choose_spec g.mem).1⟩)

theorem unitaryGroupExistsUnique (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] :
    TheoryLayer.UnitaryGroup.UnitaryGroupExistsUnique N I :=
  groupExistsUnique (unitary N I) unitary_identity unitary_product
    (fun g => ⟨adjoint g.val, unitary_adjoint g.val g.mem⟩)
    (fun g => ⟨g.mem, unitary_mul_adjoint g.val g.mem⟩)

theorem unitaryInvertible (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] :
    TheoryLayer.UnitaryGroup.UnitaryInvertible N I :=
  fun g hg => ⟨adjoint g, unitary_isInverse g hg⟩

/-- The claims of the book `TheoryLayer.Books.UnitaryGroup`, under its assumption (the claims of the book `Fields`). -/
theorem claims : TheoryLayer.UnitaryGroup.Claims1 where
  linearAlgebra := TheoryLayer.Proofs.LinearAlgebra.claims
  invertibleGroupExistsUnique := invertibleGroupExistsUnique
  unitaryGroupExistsUnique := unitaryGroupExistsUnique
  unitaryInvertible := unitaryInvertible

end TheoryLayer.Proofs.UnitaryGroup1
