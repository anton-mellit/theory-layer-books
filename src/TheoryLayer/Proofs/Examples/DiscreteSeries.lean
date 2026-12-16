import Mathlib
import TheoryLayer.Examples.DiscreteSeries
import TheoryLayer.Proofs.HighestWeight.Unique

/-!
# Proofs of the examples for the book `DiscreteSeries`

Untrusted proof code for `TheoryLayer/Examples/DiscreteSeries.lean`. Here `p = q = 1`.

* The index set `{1}` has one element, of value `1` (`val_one`); so `x₁ = a₁` and `y₁ = b₁` (`rowX_one`,
  `rowY_one`), which gives the gap condition.
* **Irreducible representations of `U(1)` are one-dimensional** (`subsingleton_of_irreducible`): `U(1)` is
  commutative, so every `A(k)` is an intertwiner from `A` to itself, a scalar by Schur's lemma; then every coordinate
  hyperplane is invariant. With a highest weight vector of weight `a`, `A(k)` is the number `k^a`
  (`entry_of_highest`).
* **The equations** (`equationsRankOne`). For `a₁ < b₁`, existence gives irreducible `C`, `D` with highest weights `a₁ + 1`, `b₁ − 1`. All
  spaces are one-dimensional, `(A ⊗ V) ⊗ (B ⊗ V̄)` acts by `k_p^{a+1} k_q^{b} k̄_q = k_p^{a+1} k_q^{b−1}`, and the
  matrix with entry `1` is an injective intertwiner; so the equation says `H₊ f(g) = 0`, i.e. `R₂₁ f(g) = 0`.
  Conversely, if `R₂₁ f(g) = 0`, then `H₊ f(g) = 0` and every intertwiner sends it to `0`. The same for `a₁ > b₁`.
* The third example, `BoundedSupportRankOne`, is not proved here; `examples_of_boundedSupportRankOne` assembles the
  examples from it.
-/

noncomputable section

namespace TheoryLayer.Proofs.Examples.DiscreteSeries

open TheoryLayer.Numbers (NumberSystem)
open TheoryLayer.Sets (Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.UnitaryGroup (conj U unitaryGroup)
open TheoryLayer.Representations (IsIrreducible IsIntertwiner zero)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn IsWeightVector HasHighestWeight diagonalAt
  IsDominant)
open TheoryLayer.DiscreteSeries (rowX rowY HasGap raise lower unitaryPQ Idx plusAction minusAction kron conjMatrix
  IsHPlus IsHMinus SatisfiesEquations)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra (finite_of_finite apply_eq product_apply)
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_conj mul_val)
open TheoryLayer.Proofs.Representations (isIrreducible_iff complexEquiv)
open TheoryLayer.Proofs.HighestWeight (pw isPowers_pw unit_of_diagonalAt)
open scoped Matrix

/-- The book's integer `1`. -/
local notation "𝟏" => TheoryLayer.Numbers.Arithmetic.one

/-! ## The index set `{1}` -/

section Index

variable {N : NumberSystem}

theorem val_one (i : Index N 𝟏) : i.val = 𝟏 := le_antisymm i.mem.2 i.mem.1

instance subsingleton_index : Subsingleton (Index N 𝟏) :=
  ⟨fun i j => Elem.ext' ((val_one i).trans (val_one j).symm)⟩

theorem rowX_one (a : Weight N 𝟏) (i : Index N 𝟏) : rowX a i = a i := by
  show a i + 1 + 1 + -(i.val + i.val) = a i
  rw [val_one, TheoryLayer.Proofs.Numbers.one_def]
  ring

theorem rowY_one (b : Weight N 𝟏) (j : Index N 𝟏) : rowY b j = b j := by
  show b j + 1 + 1 + -(j.val + j.val) = b j
  rw [val_one, TheoryLayer.Proofs.Numbers.one_def]
  ring

end Index

/-! ## Irreducible representations of `U(1)` -/

section U1

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} [TheoryLayer.Sets.Finite (Index N 𝟏)]

/-- `U(1)` is commutative. -/
theorem mul_comm_U1 (k g : Un N 𝟏) : (unitaryGroup N (Index N 𝟏)).mul k g = (unitaryGroup N (Index N 𝟏)).mul g k := by
  have := finite_of_finite (Index N 𝟏)
  let _ : Fintype (Index N 𝟏) := Fintype.ofFinite _
  refine Elem.ext' ?_
  rw [mul_val, mul_val]
  funext i j
  obtain rfl : j = i := Subsingleton.elim _ _
  rw [product_apply, product_apply, Fintype.sum_subsingleton _ j, Fintype.sum_subsingleton _ j]
  exact mul_comm _ _

/-- **An irreducible representation of `U(1)` is one-dimensional.** -/
theorem subsingleton_of_irreducible {J : Type} [TheoryLayer.Sets.Finite J] (A : Un N 𝟏 → J → J → N.C)
    (hA : IsRepresentationOfUn A) (h : IsIrreducible N A) : Subsingleton J := by
  have := finite_of_finite J
  let _ : Fintype J := Fintype.ofFinite J
  classical
  have hA' := TheoryLayer.Proofs.LieAlgebra.isRepresentation_of A hA
  let _ := unitaryGroup N (Index N 𝟏)
  let _ := TheoryLayer.UnitaryGroup.unitarySpace N (Index N 𝟏)
  have hint : ∀ k, IsIntertwiner N A A (A k) := by
    intro k g
    rw [← hA'.map_mul, ← hA'.map_mul]
    exact congrArg A (mul_comm_U1 k g)
  have hsc : ∀ k, ∃ c : N.C, A k = fun i j => c * identity J i j := fun k =>
    TheoryLayer.Proofs.Representations.schurScalar N (Un N 𝟏) J A (A k) h (hint k)
  refine ⟨fun α β => by_contra fun hαβ => ?_⟩
  let S : Submodule N.C (J → N.C) := LinearMap.ker (LinearMap.proj β)
  have hS : ∀ g, ∀ v ∈ S, Matrix.mulVec (Matrix.of (A g)) v ∈ S := by
    intro g v hv
    obtain ⟨c, hc⟩ := hsc g
    have hv' : v β = 0 := hv
    show (Matrix.of (A g) *ᵥ v) β = 0
    rw [hc]
    simp [Matrix.mulVec, dotProduct, TheoryLayer.Proofs.LinearAlgebra.identity_eq, hv']
  rcases ((isIrreducible_iff N A).1 h).2 S hS with h1 | h1
  · have h2 : (Pi.single α 1 : J → N.C) ∈ S := by
      show (Pi.single α 1 : J → N.C) β = 0
      simp [Ne.symm hαβ]
    rw [h1, Submodule.mem_bot] at h2
    have := congrFun h2 α
    simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact (TheoryLayer.Fields.Field.isField (K := N.C)).zero_ne_one this.symm
  · have h2 : (Pi.single β 1 : J → N.C) ∈ S := h1 ▸ Submodule.mem_top
    have h3 : (Pi.single β 1 : J → N.C) β = 0 := h2
    simp only [Pi.single_eq_same] at h3
    exact (TheoryLayer.Fields.Field.isField (K := N.C)).zero_ne_one h3.symm

/-- **The matrix of an irreducible representation of `U(1)` with highest weight `a`**: `A(k) = k^a`. -/
theorem entry_of_highest {J : Type} [TheoryLayer.Sets.Finite J] (A : Un N 𝟏 → J → J → N.C)
    (hA : IsRepresentationOfUn A) (h : IsIrreducible N A) (a : Weight N 𝟏) (hw : HasHighestWeight A hA a)
    (k : Un N 𝟏) (i : Index N 𝟏) (α β : J) : A k α β = pw N (k.val i i) (a i) := by
  have := finite_of_finite J
  let _ : Fintype J := Fintype.ofFinite J
  have := finite_of_finite (Index N 𝟏)
  let _ : Fintype (Index N 𝟏) := Fintype.ofFinite _
  have hJ := subsingleton_of_irreducible A hA h
  obtain ⟨v, hv0, hwv, _⟩ := hw
  obtain ⟨α0, hα0⟩ : ∃ α0, v α0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  have hk : k.val = diagonalAt i (k.val i i) := by
    funext x y
    obtain rfl := Subsingleton.elim x i
    obtain rfl := Subsingleton.elim y x
    simp [diagonalAt]
  have hu := unit_of_diagonalAt i _ k hk
  have hz : k.val i i ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hu
    exact zero_ne_one hu
  have h1 := congrFun (hwv i _ k _ hk (isPowers_pw _ hz)) α0
  rw [apply_eq] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
  rw [Fintype.sum_subsingleton _ α0] at h1
  obtain rfl := Subsingleton.elim α α0
  obtain rfl := Subsingleton.elim β α
  let _ : _root_.Field N.C := fieldOfField
  exact mul_right_cancel₀ hα0 h1

theorem diag_of_U1 (k : Un N 𝟏) (i : Index N 𝟏) : k.val = diagonalAt i (k.val i i) := by
  funext x y
  obtain rfl := Subsingleton.elim x i
  obtain rfl := Subsingleton.elim y x
  simp [diagonalAt]

theorem ne_zero_U1 (k : Un N 𝟏) (i : Index N 𝟏) : k.val i i ≠ 0 := by
  have := finite_of_finite (Index N 𝟏)
  let _ : Fintype (Index N 𝟏) := Fintype.ofFinite _
  have hu := unit_of_diagonalAt i _ k (diag_of_U1 k i)
  intro h0
  rw [h0, map_zero, mul_zero] at hu
  exact zero_ne_one hu

theorem conj_mul_U1 (k : Un N 𝟏) (i : Index N 𝟏) : conj (k.val i i) * k.val i i = 1 := by
  have := finite_of_finite (Index N 𝟏)
  let _ : Fintype (Index N 𝟏) := Fintype.ofFinite _
  have hu := unit_of_diagonalAt i _ k (diag_of_U1 k i)
  apply (complexEquiv N).injective
  rw [map_mul, map_one, TheoryLayer.Proofs.LieAlgebra.complexEquiv_apply,
    TheoryLayer.Proofs.LieAlgebra.complexEquiv_apply, complexHom_conj]
  exact hu

omit [TheoryLayer.Sets.Finite (Index N 𝟏)] in
theorem pw_succ (z : N.C) (hz : z ≠ 0) (m : N.Z) : pw N z (m + 1) = pw N z m * z := (isPowers_pw z hz).2 m

omit [TheoryLayer.Sets.Finite (Index N 𝟏)] in
theorem pw_pred (z : N.C) (hz : z ≠ 0) (m : N.Z) : pw N z (m + -1) * z = pw N z m := by
  have h : pw N z (m + -1 + 1) = pw N z (m + -1) * z := (isPowers_pw z hz).2 (m + -1)
  rw [show m + -1 + 1 = m by ring] at h
  exact h.symm

theorem nonempty_of_irreducible {J : Type} [TheoryLayer.Sets.Finite J] (A : Un N 𝟏 → J → J → N.C)
    (h : IsIrreducible N A) : Nonempty J := by
  obtain ⟨v, hv⟩ := h.1
  by_contra hJ
  exact hv (funext fun j => (hJ ⟨j⟩).elim)

end U1

/-! ## One-dimensional spaces -/

section OneDim

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem}

instance subsingleton_pair {X Y : Type} [Subsingleton X] [Subsingleton Y] : Subsingleton (Pair X Y) :=
  ⟨fun ⟨a, b⟩ ⟨a', b'⟩ => by rw [Subsingleton.elim a a', Subsingleton.elim b b']⟩

/-- The matrix with entry `1` intertwines two scalar actions with the same scalar. -/
theorem intertwine_one {X Y : Type} [TheoryLayer.Sets.Finite X] [TheoryLayer.Sets.Finite Y] [Subsingleton X]
    [Subsingleton Y] (P : X → X → N.C) (Q : Y → Y → N.C) (h : ∀ x y, P x x = Q y y) :
    product (fun (_ : Y) (_ : X) => (1 : N.C)) P = product Q (fun _ _ => 1) := by
  have := finite_of_finite X
  have := finite_of_finite Y
  let _ : Fintype X := Fintype.ofFinite _
  let _ : Fintype Y := Fintype.ofFinite _
  funext y x
  rw [product_apply, product_apply, Fintype.sum_subsingleton _ x, Fintype.sum_subsingleton _ y, h x y]
  exact (one_mul _).trans (mul_one _).symm

/-- The matrix with entry `1` on a one-dimensional space is injective. -/
theorem eq_zero_of_apply_one {X Y : Type} [TheoryLayer.Sets.Finite X] [Subsingleton X] (H : X → N.C) (y : Y)
    (h : apply (fun (_ : Y) (_ : X) => (1 : N.C)) H = zero N) (x : X) : H x = 0 := by
  have := finite_of_finite X
  let _ : Fintype X := Fintype.ofFinite _
  have h1 := congrFun h y
  rw [apply_eq] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul] at h1
  rw [Fintype.sum_subsingleton _ x] at h1
  exact h1

theorem apply_zero' {X Y : Type} [TheoryLayer.Sets.Finite X] (φ : Y → X → N.C) : apply φ (zero N) = zero N := by
  have := finite_of_finite X
  let _ : Fintype X := Fintype.ofFinite _
  rw [apply_eq]
  exact Matrix.mulVec_zero _

end OneDim

end TheoryLayer.Proofs.Examples.DiscreteSeries

namespace TheoryLayer.Proofs.Examples.DiscreteSeries

open TheoryLayer.Numbers (NumberSystem)
open TheoryLayer.Sets (Elem Pair)
open TheoryLayer.LinearAlgebra (product apply)
open TheoryLayer.UnitaryGroup (conj)
open TheoryLayer.Representations (IsIrreducible zero)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn HasHighestWeight IsDominant)
open TheoryLayer.DiscreteSeries (rowX rowY HasGap raise lower unitaryPQ plusAction minusAction kron conjMatrix
  IsHPlus IsHMinus SatisfiesEquations)
open TheoryLayer.FunctionsOnGroups (complexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.HighestWeight (pw)

/-- The book's integer `1`. -/
local notation "𝟏" => TheoryLayer.Numbers.Arithmetic.one

section Final

variable [TheoryLayer.DiscreteSeries.Claims1]

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem gapRankOne : TheoryLayer.DiscreteSeries.GapRankOne := by
  intro N _ _ g a b
  show (∀ i j, _) ↔ _
  simp only [rowX_one, rowY_one]

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem dominant_one {N : NumberSystem} (w : Weight N 𝟏) : IsDominant w := fun i j hij => by
  rw [Subsingleton.elim i j] at hij
  exact ((lt_irrefl j.val) hij).elim

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem raise_self {N : NumberSystem} (a : Weight N 𝟏) (i : Index N 𝟏) : raise a i i = a i + 1 := ite_eq_left_iff.2 fun h => (h rfl).elim

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem lower_self {N : NumberSystem} (a : Weight N 𝟏) (i : Index N 𝟏) : lower a i i = a i + -1 := ite_eq_left_iff.2 fun h => (h rfl).elim

theorem equationsRankOne : TheoryLayer.DiscreteSeries.EquationsRankOne := by
  intro N _ _ hG hc hR a b JA JB _ _ A B hA hB hAi hAw hBi hBw f hf
  have hsA := subsingleton_of_irreducible A hA hAi
  have hsB := subsingleton_of_irreducible B hB hBi
  constructor
  · intro hSE g i j r s hr hs
    constructor
    · intro hab
      obtain ⟨JC, _, C, hC, hCi, hCw⟩ :=
        TheoryLayer.HighestWeight.Claims.highestWeightExists N 1 (raise a i) (dominant_one _)
      obtain ⟨JD, _, D, hD, hDi, hDw⟩ :=
        TheoryLayer.HighestWeight.Claims.highestWeightExists N 1 (lower b j) (dominant_one _)
      have hsC := subsingleton_of_irreducible C hC hCi
      have hsD := subsingleton_of_irreducible D hD hDi
      obtain ⟨y0⟩ : Nonempty (Pair JC JD) :=
        ⟨⟨(nonempty_of_irreducible C hCi).some, (nonempty_of_irreducible D hDi).some⟩⟩
      obtain ⟨H, hH, hφ⟩ := (hSE g).1 i j (by rwa [rowX_one, rowY_one]) JC JD C D hC hD hCi hCw hDi hDw
        (fun _ _ => 1) (fun kp kq => intertwine_one _ _ fun x y => by
          simp only [plusAction, kron, conjMatrix]
          rw [entry_of_highest A hA hAi a hAw kp i, entry_of_highest B hB hBi b hBw kq j,
            entry_of_highest C hC hCi _ hCw kp i, entry_of_highest D hD hDi _ hDw kq j,
            raise_self, lower_self, Subsingleton.elim x.fst.snd i, Subsingleton.elim x.snd.snd j,
            pw_succ _ (ne_zero_U1 kp i), ← pw_pred _ (ne_zero_U1 kq j) (b j)]
          simp only [TheoryLayer.Proofs.Fields.mul_def]
          rw [mul_assoc (pw N (kq.val j j) (b j + -1)), mul_comm (kq.val j j), conj_mul_U1, mul_one])
      funext x
      obtain ⟨α, β⟩ := x
      rw [← hH i j s r α β (by rw [hs, val_one j]) (by rw [hr, val_one i])]
      exact eq_zero_of_apply_one H y0 hφ _
    · intro hab
      obtain ⟨JC, _, C, hC, hCi, hCw⟩ :=
        TheoryLayer.HighestWeight.Claims.highestWeightExists N 1 (lower a i) (dominant_one _)
      obtain ⟨JD, _, D, hD, hDi, hDw⟩ :=
        TheoryLayer.HighestWeight.Claims.highestWeightExists N 1 (raise b j) (dominant_one _)
      have hsC := subsingleton_of_irreducible C hC hCi
      have hsD := subsingleton_of_irreducible D hD hDi
      obtain ⟨y0⟩ : Nonempty (Pair JC JD) :=
        ⟨⟨(nonempty_of_irreducible C hCi).some, (nonempty_of_irreducible D hDi).some⟩⟩
      obtain ⟨H, hH, hφ⟩ := (hSE g).2 i j (by rwa [rowX_one, rowY_one]) JC JD C D hC hD hCi hCw hDi hDw
        (fun _ _ => 1) (fun kp kq => intertwine_one _ _ fun x y => by
          simp only [minusAction, kron, conjMatrix]
          rw [entry_of_highest A hA hAi a hAw kp i, entry_of_highest B hB hBi b hBw kq j,
            entry_of_highest C hC hCi _ hCw kp i, entry_of_highest D hD hDi _ hDw kq j,
            lower_self, raise_self, Subsingleton.elim x.fst.snd i, Subsingleton.elim x.snd.snd j,
            pw_succ _ (ne_zero_U1 kq j), ← pw_pred _ (ne_zero_U1 kp i) (a i)]
          simp only [TheoryLayer.Proofs.Fields.mul_def]
          rw [mul_assoc (pw N (kp.val i i) (a i + -1)), mul_comm (kp.val i i), conj_mul_U1, mul_one])
      funext x
      obtain ⟨α, β⟩ := x
      rw [← hH i j r s α β (by rw [hr, val_one i]) (by rw [hs, val_one j])]
      exact eq_zero_of_apply_one H y0 hφ _
  · intro hyp g
    constructor
    · intro i j hij JC JD _ _ C D hC hD _ _ _ _ φ _
      refine ⟨zero N, fun i' j' r s α β hr hs => ?_, apply_zero' φ⟩
      obtain rfl := Subsingleton.elim i' i
      obtain rfl := Subsingleton.elim j' j
      rw [((hyp g i' j' s r (by rw [hs, val_one]) (by rw [hr, val_one])).1
        (by rwa [rowX_one, rowY_one] at hij))]
      rfl
    · intro i j hij JC JD _ _ C D hC hD _ _ _ _ φ _
      refine ⟨zero N, fun i' j' r s α β hr hs => ?_, apply_zero' φ⟩
      obtain rfl := Subsingleton.elim i' i
      obtain rfl := Subsingleton.elim j' j
      rw [((hyp g i' j' r s (by rw [hr, val_one]) (by rw [hs, val_one])).2
        (by rwa [rowX_one, rowY_one] at hij))]
      rfl

end Final

end TheoryLayer.Proofs.Examples.DiscreteSeries
