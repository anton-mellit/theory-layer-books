import Mathlib
import TheoryLayer.Drafts.FiniteAdeles
import TheoryLayer.Proofs.Logic
import TheoryLayer.Proofs.LinearAlgebra
import TheoryLayer.Proofs.Rings
import TheoryLayer.Proofs.NumberFields
import TheoryLayer.Proofs.FiniteAdeles.Basic
import TheoryLayer.Proofs.FiniteAdeles.Operations
import TheoryLayer.Proofs.FiniteAdeles.Ring

/-!
# Finite adeles: matrices and the adelic unitary group

Untrusted proof code for the book `TheoryLayer.Drafts.FiniteAdeles`. With the second claim, the finite adeles of `E`
are a commutative ring of Mathlib (the scoped instance `TheoryLayer.Proofs.Rings.commRingOfCommRing`), and the book's
matrices of adeles, with `ringProduct` and `ringIdentity`, are Mathlib's `Matrix I I (FiniteAdele N E)`
(`TheoryLayer.Proofs.Rings.ringProduct_eq`, `ringIdentity_eq_one`).

**Bridges**:

* `adeleOfHom hE : subring hE →+* FiniteAdele N E`: the diagonal embedding as a ring homomorphism from `E` (a
  Mathlib `Subring N.C`); `adelicMatrix_eq`: the book's `adelicMatrix` is `Matrix.map` along it;
* `conjHom : FiniteAdele N E →+* FiniteAdele N E`: conjugation of adeles (CM field); `adelicAdjoint_eq`: the book's
  adjoint is `(gᵀ).map conjHom`, so `adj (g h) = adj h adj g`;
* `mem_adelicUnitaryGroup_iff`: `g ∈ G(𝔸_{F,f})` iff `IsUnit g ∧ adj g * (Hₐ * g) = Hₐ` in Mathlib's matrix ring;
* integral adeles (`isIntegralAdele_add`, `_mul`, `_sum`) and congruences modulo `n` (`cong_add`, `cong_mul`,
  `cong_sum`: on integral adeles, congruence modulo `n Ô_E` is compatible with sums and products).

The claims: `adelicGroup`, `rationalPointsAdelic` (the inverse of a matrix with entries in `E` has entries in `E`:
its determinant is a unit of the subring `E`), `principalCongruenceOpenCompact`; and `doubleCosetsFinite`, proved
from the statement `BorelFinitenessPrincipal` (Borel's finiteness theorem for the principal congruence subgroups),
which is **not proved** in these files. This file contains no `sorry`.
-/

noncomputable section

namespace TheoryLayer.Proofs.FiniteAdeles

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included image)
open TheoryLayer.Logic (the)
open TheoryLayer.Proofs.Logic (the_spec eq_the)
open TheoryLayer.UnitaryGroup (conj adjoint)
open TheoryLayer.LinearAlgebra (product IsInvertible IsInverse)
open TheoryLayer.Arithmetic (Divides)
open TheoryLayer.AlgebraicNumbers (toC)
open TheoryLayer.NumberFields (IsSubfield IsNumberField integers IsCMField NumberField CMField)
open TheoryLayer.FiniteAdeles (Modulus coset IsCoset IsFiniteAdele FiniteAdele IsAdeleSum IsAdeleNeg IsAdeleProduct
  adeleOf adeleConj adelicMatrix adelicAdjoint adelicUnitaryGroup principalCongruence IsOpenCompactSubgroup
  IsMatrixOver unitaryGroupOver IsIntegralAdele IsIntegralMatrix HasDenominator AdeleCongruent)
open TheoryLayer.Rings (ringProduct ringIdentity IsRingInverse IsRingInvertible IsRingMatrixGroup)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.Rings

attribute [local instance 100] TheoryLayer.Proofs.Fields.commRingOfField

/-! ## The subfield `E` as a Mathlib subring of the book's `ℂ` -/

section Subring

variable [TheoryLayer.Fields.Claims] {N : NumberSystem} {E : Subset N.C}

/-- A subfield of the book as a Mathlib subring of `N.C`. -/
def subring (hE : IsSubfield N E) : Subring N.C where
  carrier := {z | E z}
  zero_mem' := hE.zero_mem
  one_mem' := hE.one_mem
  add_mem' := fun {a b} ha hb => hE.add_mem a b ha hb
  mul_mem' := fun {a b} ha hb => hE.mul_mem a b ha hb
  neg_mem' := fun {a} ha => hE.neg_mem a ha

/-- A matrix with entries in `E`, as a matrix over the subring `E`. -/
def toSub (hE : IsSubfield N E) {I J : Type} (A : I → J → N.C) (hA : ∀ i j, E (A i j)) :
    Matrix I J (subring hE) :=
  Matrix.of fun i j => ⟨A i j, hA i j⟩

theorem toSub_map (hE : IsSubfield N E) {I J : Type} (A : I → J → N.C) (hA : ∀ i j, E (A i j)) :
    (toSub hE A hA).map (subring hE).subtype = Matrix.of A := rfl

/-- **Inverses of matrices over `E`**: an invertible complex matrix with entries in `E` is a unit of the matrix ring
over the subring `E` (its determinant is a non-zero element of `E`, whose inverse lies in `E`). -/
theorem isUnit_toSub (hE : IsSubfield N E) {I : Type} [TheoryLayer.Sets.Finite I]
    [Fintype I] [DecidableEq I] (A : I → I → N.C) (hA : ∀ i j, E (A i j)) (h : IsInvertible A) :
    IsUnit (toSub hE A hA) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨h1, -⟩ := (TheoryLayer.Proofs.LinearAlgebra.isInverse_iff A B).1 hB
  have hdet : (Matrix.of A).det * (Matrix.of B).det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hdetA : (Matrix.of A).det = (subring hE).subtype (toSub hE A hA).det := by
    rw [RingHom.map_det]; rfl
  have hBE : E (Matrix.of B).det := hE.inv_mem _ _ (by rw [hdetA]; exact ((toSub hE A hA).det).2) hdet
  rw [Matrix.isUnit_iff_isUnit_det]
  refine IsUnit.of_mul_eq_one (⟨_, hBE⟩ : subring hE) (Subtype.ext ?_)
  show (subring hE).subtype (toSub hE A hA).det * (Matrix.of B).det = 1
  rw [← hdetA, hdet]

end Subring

/-! ## The diagonal embedding and conjugation as ring homomorphisms -/

section Homs

variable [c : TheoryLayer.FiniteAdeles.Claims2] {N : NumberSystem} {E : Subset N.C}

omit c in
theorem adeleOf_congr [TheoryLayer.FiniteAdeles.Claims1] [NumberField N E] {z w : N.C} (h : z = w) (hz : E z)
    (hw : E w) : adeleOf N E z hz = adeleOf N E w hw := by
  subst h; rfl

variable [hE : NumberField N E]

/-- **The diagonal embedding** `E → 𝔸_{E,f}` as a ring homomorphism of Mathlib. -/
noncomputable def adeleOfHom : subring hE.isNumberField.isSubfield →+* FiniteAdele N E where
  toFun z := adeleOf N E z.1 z.2
  map_one' := rfl
  map_mul' z w := adeleOf_mul (E := E) z.1 w.1 z.2 w.2 _
  map_zero' := rfl
  map_add' z w := adeleOf_add (E := E) z.1 w.1 z.2 w.2 _

theorem adeleOfHom_apply (z : subring hE.isNumberField.isSubfield) : adeleOfHom z = adeleOf N E z.1 z.2 := rfl

/-- **Bridge: the book's `adelicMatrix` is `Matrix.map` along the diagonal embedding.** -/
theorem adelicMatrix_eq {I J : Type} (A : I → J → N.C) (hA : IsMatrixOver N E A) :
    Matrix.of (adelicMatrix N E A hA) = (toSub hE.isNumberField.isSubfield A hA).map adeleOfHom := rfl

end Homs

section Conj

variable [c : TheoryLayer.FiniteAdeles.Claims2] {N : NumberSystem} {E : Subset N.C} [hE : CMField N E]

/-- **Conjugation of adeles** as a ring homomorphism of Mathlib. -/
noncomputable def conjHom : FiniteAdele N E →+* FiniteAdele N E where
  toFun := adeleConj N E
  map_one' := by
    have h1 := hE.isCMField.isNumberField.isSubfield.one_mem
    refine (adeleConj_adeleOf _ h1 (hE.isCMField.conj_mem _ h1)).trans (adeleOf_congr ?_ _ _)
    exact TheoryLayer.Proofs.UnitaryGroup1.conj_one
  map_mul' := adeleConj_mul
  map_zero' := by
    have h0 := hE.isCMField.isNumberField.isSubfield.zero_mem
    refine (adeleConj_adeleOf _ h0 (hE.isCMField.conj_mem _ h0)).trans (adeleOf_congr ?_ _ _)
    exact TheoryLayer.Proofs.UnitaryGroup1.conj_zero
  map_add' := adeleConj_add

theorem conjHom_apply (x : FiniteAdele N E) : conjHom x = adeleConj N E x := rfl

/-- The adjoint of a matrix of adeles, in Mathlib's terms. -/
noncomputable def adj {I : Type} (g : Matrix I I (FiniteAdele N E)) : Matrix I I (FiniteAdele N E) :=
  g.transpose.map conjHom

/-- **Bridge: the book's adjoint of matrices of adeles.** -/
theorem adelicAdjoint_eq {I : Type} (g : I → I → FiniteAdele N E) :
    Matrix.of (adelicAdjoint N E g) = adj (Matrix.of g) := rfl

theorem adj_mul {I : Type} [Fintype I] (g h : Matrix I I (FiniteAdele N E)) : adj (g * h) = adj h * adj g := by
  rw [adj, adj, adj, Matrix.transpose_mul, Matrix.map_mul]

theorem adj_one {I : Type} [DecidableEq I] : adj (1 : Matrix I I (FiniteAdele N E)) = 1 := by
  rw [adj, Matrix.transpose_one, Matrix.map_one _ (map_zero conjHom) (map_one conjHom)]

/-- Conjugation of matrices over `E`. -/
def conjSub {I J : Type} (A : Matrix I J (subring hE.isCMField.isNumberField.isSubfield)) :
    Matrix I J (subring hE.isCMField.isNumberField.isSubfield) :=
  Matrix.of fun i j => ⟨conj (A i j).1, hE.isCMField.conj_mem _ (A i j).2⟩

theorem conjSub_map {I J : Type} (A : Matrix I J (subring hE.isCMField.isNumberField.isSubfield)) :
    (conjSub A).map adeleOfHom = (A.map adeleOfHom).map conjHom := by
  ext i j
  exact (adeleConj_adeleOf (E := E) (A i j).1 (A i j).2 (hE.isCMField.conj_mem _ (A i j).2)).symm

/-- `conjSub` along the subring inclusion is complex conjugation of the entries. -/
theorem conjSub_subtype {I J : Type} (A : Matrix I J (subring hE.isCMField.isNumberField.isSubfield)) :
    (conjSub A).map (subring hE.isCMField.isNumberField.isSubfield).subtype =
      Matrix.of fun i j => conj ((A.map (subring hE.isCMField.isNumberField.isSubfield).subtype) i j) := rfl

end Conj

/-! ## The adelic unitary group -/

section Group

variable [c : TheoryLayer.FiniteAdeles.Claims2] [TheoryLayer.Rings.Claims1] {N : NumberSystem} {E : Subset N.C}
  [hE : CMField N E]

/-- **Bridge: the adelic unitary group** in Mathlib's matrix ring: `g ∈ G(𝔸_{F,f})` iff `g` is a unit and
`adj g * (Hₐ * g) = Hₐ`. -/
theorem mem_adelicUnitaryGroup_iff {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] [DecidableEq I]
    (H : I → I → N.C) (hH : IsMatrixOver N E H) (g : I → I → FiniteAdele N E) :
    adelicUnitaryGroup N E H hH g ↔
      IsUnit (Matrix.of g) ∧ adj (Matrix.of g) * (Matrix.of (adelicMatrix N E H hH) * Matrix.of g) =
        Matrix.of (adelicMatrix N E H hH) := by
  show IsRingInvertible g ∧ ringProduct (adelicAdjoint N E g) (ringProduct (adelicMatrix N E H hH) g) =
    adelicMatrix N E H hH ↔ _
  rw [isRingInvertible_iff_isUnit, ringProduct_eq, ringProduct_eq]
  exact Iff.rfl

theorem adelicGroup (N : NumberSystem) : TheoryLayer.FiniteAdeles.AdelicGroup N := by
  intro E hE I _ H hH
  classical
  have := TheoryLayer.Proofs.Rings.finite_of_finite I
  let _ := Fintype.ofFinite I
  refine ⟨?_, fun g h hg hh => ?_, fun g hg => ?_⟩
  · rw [mem_adelicUnitaryGroup_iff, show Matrix.of (ringIdentity I : I → I → FiniteAdele N E) = 1 from
      ringIdentity_eq_one I]
    exact ⟨isUnit_one, by rw [adj_one, one_mul, mul_one]⟩
  · rw [mem_adelicUnitaryGroup_iff] at hg hh ⊢
    rw [show Matrix.of (ringProduct g h) = Matrix.of g * Matrix.of h from ringProduct_eq g h]
    refine ⟨hg.1.mul hh.1, ?_⟩
    rw [adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Matrix.of g), ← Matrix.mul_assoc (adj (Matrix.of g)),
      hg.2, hh.2]
  · rw [mem_adelicUnitaryGroup_iff] at hg
    obtain ⟨⟨u, hu⟩, hgH⟩ := hg
    let v : Matrix I I (FiniteAdele N E) := ((u⁻¹ : (Matrix I I (FiniteAdele N E))ˣ) : Matrix I I _)
    have hgv : Matrix.of g * v = 1 := by rw [← hu]; exact u.mul_inv
    have hvg : v * Matrix.of g = 1 := by rw [← hu]; exact u.inv_mul
    refine ⟨fun i j => v i j, ?_, (isRingInverse_iff _ _).2 ⟨hgv, hvg⟩⟩
    rw [mem_adelicUnitaryGroup_iff]
    refine ⟨⟨u⁻¹, rfl⟩, ?_⟩
    show adj v * (Matrix.of (adelicMatrix N E H hH) * v) = Matrix.of (adelicMatrix N E H hH)
    calc adj v * (Matrix.of (adelicMatrix N E H hH) * v)
        = adj v * ((adj (Matrix.of g) * (Matrix.of (adelicMatrix N E H hH) * Matrix.of g)) * v) := by rw [hgH]
      _ = adj (Matrix.of g * v) * Matrix.of (adelicMatrix N E H hH) * (Matrix.of g * v) := by
          rw [adj_mul]; simp only [Matrix.mul_assoc]
      _ = Matrix.of (adelicMatrix N E H hH) := by rw [hgv, adj_one, one_mul, mul_one]

theorem rationalPointsAdelic (N : NumberSystem) : TheoryLayer.FiniteAdeles.RationalPointsAdelic N := by
  intro E hE I _ H hH γ hγ
  classical
  have := TheoryLayer.Proofs.Rings.finite_of_finite I
  let _ := Fintype.ofFinite I
  obtain ⟨hγE, hγinv, hγH⟩ := hγ
  have hS := hE.isCMField.isNumberField.isSubfield
  let γS := toSub hS γ hγE
  let HS := toSub hS H hH
  -- the identity `γ* H γ = H` over the subring `E`
  have hrel : conjSub γS.transpose * (HS * γS) = HS := by
    apply Matrix.map_injective (f := (subring hS).subtype) Subtype.val_injective
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul]
    have h1 := hγH
    rw [TheoryLayer.Proofs.LinearAlgebra.product_eq, TheoryLayer.Proofs.LinearAlgebra.product_eq] at h1
    exact h1
  rw [mem_adelicUnitaryGroup_iff, adelicMatrix_eq, adelicMatrix_eq]
  refine ⟨(isUnit_toSub hS γ hγE hγinv).map (adeleOfHom.mapMatrix), ?_⟩
  rw [adj, ← Matrix.transpose_map, ← conjSub_map, ← Matrix.map_mul, ← Matrix.map_mul, hrel]

end Group

/-! ## Integral adeles and congruences -/

section Integral

variable [c : TheoryLayer.FiniteAdeles.Claims2] {N : NumberSystem} {E : Subset N.C} [hE : NumberField N E]

theorem isIntegralAdele_zero : IsIntegralAdele N E (0 : FiniteAdele N E) := fun n a ha => by
  have hN := hE.isNumberField
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff 0 a n.val).1 ha
  exact integers_add hN (integers_zero hN) (integers_mul hN (integers_toC hN _) hb)

theorem isIntegralAdele_one : IsIntegralAdele N E (1 : FiniteAdele N E) := fun n a ha => by
  have hN := hE.isNumberField
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff 1 a n.val).1 ha
  exact integers_add hN (integers_one hN) (integers_mul hN (integers_toC hN _) hb)

theorem isIntegralAdele_add {x y : FiniteAdele N E} (hx : IsIntegralAdele N E x) (hy : IsIntegralAdele N E y) :
    IsIntegralAdele N E (x + y) := fun n a ha => by
  have hN := hE.isNumberField
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x n
  obtain ⟨q, -, hq⟩ := adele_nonempty hN y n
  have h1 : (x + y).val n (p + q) := add_spec x y n p q hp hq
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff _ a n.val).1 (adele_coset hN (x + y) n h1 ha)
  exact integers_add hN (integers_add hN (hx n p hp) (hy n q hq)) (integers_mul hN (integers_toC hN _) hb)

theorem isIntegralAdele_mul {x y : FiniteAdele N E} (hx : IsIntegralAdele N E x) (hy : IsIntegralAdele N E y) :
    IsIntegralAdele N E (x * y) := fun n a ha => by
  have hN := hE.isNumberField
  obtain ⟨M, hM⟩ := mul_spec x y n
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x M
  obtain ⟨q, -, hq⟩ := adele_nonempty hN y M
  have h1 : (x * y).val n (p * q) := hM M (divides_refl _) p q hp hq
  obtain ⟨b, hb, rfl⟩ := (mem_coset_iff _ a n.val).1 (adele_coset hN (x * y) n h1 ha)
  exact integers_add hN (integers_mul hN (hx M p hp) (hy M q hq)) (integers_mul hN (integers_toC hN _) hb)

theorem isIntegralAdele_sum {ι : Type} (s : Finset ι) (f : ι → FiniteAdele N E)
    (h : ∀ i ∈ s, IsIntegralAdele N E (f i)) : IsIntegralAdele N E (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsIntegralAdele N E) (fun _ _ => isIntegralAdele_add) isIntegralAdele_zero h

theorem isIntegralMatrix_one {I : Type} [DecidableEq I] (i j : I) :
    IsIntegralAdele N E ((1 : Matrix I I (FiniteAdele N E)) i j) := by
  rw [Matrix.one_apply]
  split_ifs
  · exact isIntegralAdele_one
  · exact isIntegralAdele_zero

theorem isIntegralMatrix_mul {I : Type} [Fintype I] {g h : Matrix I I (FiniteAdele N E)}
    (hg : ∀ i j, IsIntegralAdele N E (g i j)) (hh : ∀ i j, IsIntegralAdele N E (h i j)) (i j : I) :
    IsIntegralAdele N E ((g * h) i j) := by
  rw [Matrix.mul_apply]
  exact isIntegralAdele_sum _ _ fun k _ => isIntegralAdele_mul (hg i k) (hh k j)

/-- Congruence modulo `n Ô_E` is compatible with sums. -/
theorem cong_add {n : Modulus N} {x x' y y' : FiniteAdele N E} (hx : x.val n = x'.val n) (hy : y.val n = y'.val n) :
    (x + y).val n = (x' + y').val n := by
  have hN := hE.isNumberField
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x n
  obtain ⟨q, -, hq⟩ := adele_nonempty hN y n
  have hp' : x'.val n p := hx ▸ hp
  have hq' : y'.val n q := hy ▸ hq
  rw [adele_eq_coset hN (x + y) n (add_spec x y n p q hp hq),
    adele_eq_coset hN (x' + y') n (add_spec x' y' n p q hp' hq')]

/-- **Congruence modulo `n Ô_E` is compatible with products of integral adeles.** -/
theorem cong_mul {n : Modulus N} {x x' y y' : FiniteAdele N E} (hxI : IsIntegralAdele N E x)
    (hyI : IsIntegralAdele N E y') (hx : x.val n = x'.val n) (hy : y.val n = y'.val n) :
    (x * y).val n = (x' * y').val n := by
  have hN := hE.isNumberField
  obtain ⟨M1, h1⟩ := mul_spec x y n
  obtain ⟨M2, h2⟩ := mul_spec x' y' n
  let m := Modulus.mul (Modulus.mul M1 M2) n
  obtain ⟨p, -, hp⟩ := adele_nonempty hN x m
  obtain ⟨q, -, hq⟩ := adele_nonempty hN y m
  obtain ⟨p', -, hp'⟩ := adele_nonempty hN x' m
  obtain ⟨q', -, hq'⟩ := adele_nonempty hN y' m
  have hnm : Divides N n.val m.val := divides_mul_left _ _
  have hpq : (x * y).val n (p * q) := h1 m (divides_mul_mul_left _ _ _) p q hp hq
  have hpq' : (x' * y').val n (p' * q') := h2 m (divides_mul_mul_mid _ _ _) p' q' hp' hq'
  have cp : coset N E p' n.val p := by
    have := adele_mono x' hnm hp'
    rw [← hx] at this
    exact adele_coset hN x n this (adele_mono x hnm hp)
  have cq : coset N E q' n.val q := by
    have := adele_mono y hnm hq
    rw [hy] at this
    exact adele_coset hN y' n (adele_mono y' hnm hq') this
  have h3 : coset N E (p' * q') n.val (p * q) :=
    coset_mul_integral hN (hxI m p hp) (hyI m q' hq') cp cq
  rw [adele_eq_coset hN (x * y) n hpq, adele_eq_coset hN (x' * y') n hpq', coset_eq_of_mem hN h3]

theorem cong_sum {n : Modulus N} {ι : Type} (s : Finset ι) (f f' : ι → FiniteAdele N E)
    (h : ∀ i ∈ s, (f i).val n = (f' i).val n) : (∑ i ∈ s, f i).val n = (∑ i ∈ s, f' i).val n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact cong_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Congruence of matrices modulo `n Ô_E` is compatible with products of integral matrices. -/
theorem cong_matrix_mul {n : Modulus N} {I : Type} [Fintype I] {g h g' h' : Matrix I I (FiniteAdele N E)}
    (hg : ∀ i j, IsIntegralAdele N E (g i j)) (hh : ∀ i j, IsIntegralAdele N E (h' i j))
    (cg : ∀ i j, (g i j).val n = (g' i j).val n) (ch : ∀ i j, (h i j).val n = (h' i j).val n) (i j : I) :
    ((g * h) i j).val n = ((g' * h') i j).val n := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact cong_sum _ _ _ fun k _ => cong_mul (hg i k) (hh k j) (cg i k) (ch k j)

end Integral

/-! ## Principal congruence subgroups -/

section Congruence

variable [c : TheoryLayer.FiniteAdeles.Claims2] [TheoryLayer.Rings.Claims1]

theorem principalCongruenceOpenCompact (N : NumberSystem) :
    TheoryLayer.FiniteAdeles.PrincipalCongruenceOpenCompact N := by
  intro E hE I _ H hH n
  classical
  have := TheoryLayer.Proofs.Rings.finite_of_finite I
  let _ := Fintype.ofFinite I
  have hG := adelicGroup N E I H hH
  have hone : (ringIdentity I : I → I → FiniteAdele N E) = (1 : Matrix I I (FiniteAdele N E)) :=
    ringIdentity_eq_one I
  have hprod : ∀ g h : I → I → FiniteAdele N E, ringProduct g h = Matrix.of g * Matrix.of h :=
    fun g h => ringProduct_eq g h
  refine ⟨fun g hg => hg.1, ⟨?_, fun g h hg hh => ?_, fun g hg => ?_⟩, ⟨n, fun g hg => hg⟩,
    ⟨Modulus.one, fun g hg i j m a ha => ?_⟩⟩
  · -- the identity
    refine ⟨hG.one_mem, fun i j => ?_, ⟨ringIdentity I, (isRingInverse_iff _ _).2 ⟨?_, ?_⟩, fun i j => ?_⟩,
      fun i j => rfl⟩
    · rw [hone]; exact isIntegralMatrix_one i j
    · rw [hone]; exact mul_one _
    · rw [hone]; exact mul_one _
    · rw [hone]; exact isIntegralMatrix_one i j
  · -- products
    obtain ⟨hgG, hgI, ⟨g', hgg', hg'I⟩, hgc⟩ := hg
    obtain ⟨hhG, hhI, ⟨h', hhh', hh'I⟩, hhc⟩ := hh
    obtain ⟨hgg'1, hgg'2⟩ := (isRingInverse_iff _ _).1 hgg'
    obtain ⟨hhh'1, hhh'2⟩ := (isRingInverse_iff _ _).1 hhh'
    have hgc' : ∀ i j, (g i j).val n = ((1 : Matrix I I (FiniteAdele N E)) i j).val n := fun i j => by
      rw [← hone]; exact hgc i j
    have hhc' : ∀ i j, (h i j).val n = ((1 : Matrix I I (FiniteAdele N E)) i j).val n := fun i j => by
      rw [← hone]; exact hhc i j
    refine ⟨hG.mul_mem g h hgG hhG, fun i j => ?_, ⟨ringProduct h' g', (isRingInverse_iff _ _).2 ⟨?_, ?_⟩,
      fun i j => ?_⟩, fun i j => ?_⟩
    · rw [hprod]; exact isIntegralMatrix_mul hgI hhI i j
    · rw [hprod, hprod]
      show Matrix.of g * Matrix.of h * (Matrix.of h' * Matrix.of g') = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of h), hhh'1, Matrix.one_mul, hgg'1]
    · rw [hprod, hprod]
      show Matrix.of h' * Matrix.of g' * (Matrix.of g * Matrix.of h) = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of g'), hgg'2, Matrix.one_mul, hhh'2]
    · rw [hprod]; exact isIntegralMatrix_mul hh'I hg'I i j
    · show (ringProduct g h i j).val n = (ringIdentity I i j : FiniteAdele N E).val n
      rw [hprod, hone, ← Matrix.mul_one (1 : Matrix I I (FiniteAdele N E))]
      exact cong_matrix_mul hgI (fun i j => isIntegralMatrix_one i j) hgc' hhc' i j
  · -- inverses
    obtain ⟨hgG, hgI, ⟨g', hgg', hg'I⟩, hgc⟩ := hg
    obtain ⟨h0, hh0G, hgh0⟩ := hG.inv_mem g hgG
    obtain ⟨B, -, huniq⟩ := TheoryLayer.Proofs.Rings.ringInverseExistsUnique (FiniteAdele N E) I I g ⟨g', hgg'⟩
    have hh0 : h0 = g' := (huniq h0 hgh0).trans (huniq g' hgg').symm
    subst hh0
    obtain ⟨hgg'1, hgg'2⟩ := (isRingInverse_iff _ _).1 hgg'
    have hgc' : ∀ i j, (g i j).val n = ((1 : Matrix I I (FiniteAdele N E)) i j).val n := fun i j => by
      rw [← hone]; exact hgc i j
    refine ⟨h0, ⟨hh0G, hg'I, ⟨g, ⟨hgg'.2, hgg'.1⟩, hgI⟩, fun i j => ?_⟩, hgg'⟩
    have h1 := cong_matrix_mul (g := Matrix.of g) (h := Matrix.of h0) (g' := 1) (h' := Matrix.of h0) hgI hg'I hgc'
      (fun _ _ => rfl) i j
    rw [hgg'1, Matrix.one_mul] at h1
    show (h0 i j).val n = (ringIdentity I i j : FiniteAdele N E).val n
    rw [hone]
    exact h1.symm
  · -- bounded denominators
    show integers N E (toC N 1 * a)
    rw [toC_one, one_mul]
    exact hg.2.1 i j m a ha

/-! ## Finiteness of class numbers -/

/-- **Borel's finiteness theorem for the principal congruence subgroups** (the statement; it is not proved in these
files).

For a CM field `E` with totally real subfield `F = E⁺`, an invertible Hermitian matrix `H` with entries in `E`, the
unitary group `G = U(H)` over `F`, and a modulus `n`, the double coset space `G(F) \ G(𝔸_{F,f}) / K(n)` is finite:
there are finitely many `r_d ∈ G(𝔸_{F,f})` such that every `g ∈ G(𝔸_{F,f})` is `γ r_d k` with `γ ∈ G(F)` (embedded
diagonally) and `k` in the principal congruence subgroup `K(n)`.

This is the finiteness of class numbers of the reductive group `G` (A. Borel, *Some finiteness properties of adele
groups over number fields*, Publ. Math. IHÉS 16 (1963), Thm. 5.1; Borel–Harish-Chandra), stated in the book's terms
(`adelicUnitaryGroup`, `unitaryGroupOver`, `principalCongruence`, the diagonal embedding `adelicMatrix`). It is not in
Mathlib. The compact edition proves it only for the positive-definite standard form (`Space E n 1`, in
`Adelic/Transference/MassBasic.lean`: `Space.hasFiniteType_of_isLevel`, from the cocompactness
`Space.exists_isCompact_finitePart` of `Γ_f`), not for an arbitrary Hermitian `H`. -/
def BorelFinitenessPrincipal : Prop :=
  ∀ (N : NumberSystem) (E : Subset N.C) [CMField N E] (I : Type) [TheoryLayer.Sets.Finite I] (H : I → I → N.C)
    (hH : IsMatrixOver N E H), adjoint H = H → IsInvertible H → ∀ n : Modulus N,
    ∃ (D : Type) (_ : TheoryLayer.Sets.Finite D) (r : D → I → I → FiniteAdele N E),
      (∀ d, adelicUnitaryGroup N E H hH (r d)) ∧
      ∀ g, adelicUnitaryGroup N E H hH g →
        ∃ (d : D) (γ : I → I → N.C) (hγ : unitaryGroupOver N E H γ) (k : I → I → FiniteAdele N E),
          principalCongruence N E H hH n k ∧
            g = ringProduct (adelicMatrix N E γ hγ.1) (ringProduct (r d) k)

/-- **Finiteness of the double cosets** `G(F) \ G(𝔸_{F,f}) / K`, from Borel's theorem for the principal congruence
subgroups (`BorelFinitenessPrincipal`): an open compact subgroup `K` contains a principal congruence subgroup `K(n)`. -/
theorem doubleCosetsFinite (hB : BorelFinitenessPrincipal) (N : NumberSystem) :
    TheoryLayer.FiniteAdeles.DoubleCosetsFinite N := by
  intro E _ I _ H hH hHerm hinv K hK
  obtain ⟨n, hn⟩ := hK.isOpen
  obtain ⟨D, hD, r, hr, hg⟩ := hB N E I H hH hHerm hinv n
  refine ⟨D, hD, r, hr, fun g hgG => ?_⟩
  obtain ⟨d, γ, hγ, k, hk, rfl⟩ := hg g hgG
  exact ⟨d, γ, hγ, k, hn k hk, rfl⟩

end Congruence

end TheoryLayer.Proofs.FiniteAdeles
