import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Unitary
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Box

/-!
# The isotypic components of `A ⊗ V` and `A ⊗ V*` are detected by intertwiners

Untrusted proof code. Let `A`, `B` be irreducible representations of `U(p)`, `U(q)` of the book `HighestWeight`, with
highest weights `a`, `b`; `gen A`, `gen B` are the operators `dA(E_ik)`, `dB(E_jl)` of `Unitary.lean`, and
`plusProj`, `minusProj` the projectors of `Projectors.lean`.

* `toM`, `ofM`: matrices over the book's complex numbers as matrices of Mathlib over `ℂ`, and back. The actions
  `plusAction`, `minusAction` of the book `DiscreteSeries` become `(A(k_p) ⊗ k_p) ⊗ (B(k_q) ⊗ conj k_q)` and
  `(A(k_p) ⊗ conj k_p) ⊗ (B(k_q) ⊗ k_q)` (`toM_plusAction`, `toM_minusAction`), in terms of the representations
  `tensRep`, `tensRepDual` of `Tensor.lean`.
* `separation_plus`, `separation_minus`: for one group. If `C` is irreducible with highest weight `a + e_i` and
  `x ≠ 0` is fixed by the projector `plusProj_i` of `A ⊗ V`, there is a matrix `φ` with
  `φ (A(g) ⊗ g) = C(g) φ` for all unitary `g` and `φ x ≠ 0`; the same for `A ⊗ V*`, `minusProj_i` and `a − e_i`.
* **B2** (`box_plus_eq_zero`, `box_minus_eq_zero`). Let `H` be a vector of the book indexed by the pairs
  `((α, i'), (β, j'))`. If every intertwiner `φ` from `plusAction A B` to `C ⊗ D`, for all irreducible `C`, `D` with
  highest weights `a + e_i`, `b − e_j`, has `φ H = 0` (the inner statement of the equations of the book), then
  `box (plusProj (gen A) (wtZ a) i) (minusProj (gen B) (wtZ b) j) H = 0`. The same for `minusAction`, the weights
  `a − e_i`, `b + e_j` and `box (minusProj …) (plusProj …)`.

  Proof. If the row `i` may not receive a box (or `j` may not lose one), the projector is `0`. Otherwise `a + e_i`
  and `b − e_j` are dominant and the claim `HighestWeightExists` gives irreducible `C`, `D`. For intertwiners `φ₁`
  from `A ⊗ V` to `C` and `φ₂` from `B ⊗ V*` to `D`, `(φ₁ P) ⊗ (φ₂ Q)` is an intertwiner from `plusAction A B` to
  `C ⊗ D`, where `P`, `Q` are the projectors (they commute with the groups); so it kills `H`. By separation for
  tensor products (`kronC_mulVec_eq_zero_of_separated`), `(P ⊗ Q) H = 0`.
* `box_proj_sum`: `Σ_{i, j} box (plusProj_i) (minusProj_j) H = H` over the allowed rows, and the same for
  `box (minusProj_i) (plusProj_j)`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.PieriBridge

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.Representations (IsIrreducible zero)
open TheoryLayer.HighestWeight (Index Weight IsDominant Un IsRepresentationOfUn HasHighestWeight
  IsHighestWeightVector)
open TheoryLayer.DiscreteSeries (raise lower plusAction minusAction kron conjMatrix)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective complexHom_conj toMatrix toMatrix_apply
  unitary_iff_toMatrix)
open TheoryLayer.Proofs.Representations (complexEquiv)
open TheoryLayer.Proofs.LieAlgebra (repMatrix repMatrix_val IsContRep unitarySet isContRep_repMatrix dC)
open TheoryLayer.Proofs.HighestWeight (toVec toVec_ne_zero irreducible_C weight_C raising_C
  irreducibleHasHighestWeight)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Pieri
open Matrix

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem}

/-! ## Matrices of the book and matrices of Mathlib -/

section Convert

variable {I J L : Type}

/-- A matrix over the book's complex numbers as a matrix of Mathlib over `ℂ`. -/
def toM (φ : I → J → N.C) : Matrix I J ℂ := Matrix.of fun x y => complexHom N (φ x y)

variable (N) in
/-- A matrix of Mathlib over `ℂ` as a matrix over the book's complex numbers. -/
def ofM (M : Matrix I J ℂ) : I → J → N.C := fun x y => (complexEquiv N).symm (M x y)

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem toM_ofM (M : Matrix I J ℂ) : toM (ofM N M) = M := by
  ext x y
  exact (complexEquiv N).apply_symm_apply (M x y)

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem toM_injective : Function.Injective (toM (N := N) (I := I) (J := J)) := fun φ ψ h => by
  funext x y
  exact complexHom_injective N (congrFun (congrFun h x) y)

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem toM_product [TheoryLayer.Sets.Finite J] (φ : I → J → N.C) (ψ : J → L → N.C) :
    toM (product φ ψ) = toM φ * toM ψ := by
  rw [product_eq]
  exact Matrix.map_mul (f := complexHom N)

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem toM_apply_vec [TheoryLayer.Sets.Finite J] (φ : I → J → N.C) (v : J → N.C) :
    (fun x => complexHom N (apply φ v x)) = toM φ *ᵥ fun y => complexHom N (v y) := by
  funext x
  rw [apply_eq, RingHom.map_mulVec]
  rfl

omit [TheoryLayer.DiscreteSeries.Claims1] in
/-- **A matrix of the book is an intertwiner if its matrix over `ℂ` is.** -/
theorem product_intertwiner {V W : Type} [TheoryLayer.Sets.Finite V] [TheoryLayer.Sets.Finite W] (φ : W → V → N.C)
    (P : V → V → N.C) (S : W → W → N.C) (h : toM φ * toM P = toM S * toM φ) : product φ P = product S φ :=
  toM_injective (by rw [toM_product, toM_product, h])

theorem toM_kron {A A' B B' : Type} (M : A → A' → N.C) (M' : B → B' → N.C) :
    toM (kron M M') = kronC (toM M) (toM M') :=
  toMatrix_kron M M'

omit [TheoryLayer.DiscreteSeries.Claims1] in
theorem toM_conjMatrix (M : I → J → N.C) : toM (conjMatrix M) = (toM M).map (starRingEnd ℂ) := by
  ext x y
  exact complexHom_conj N (M x y)

end Convert

section Actions

variable {p q : N.Z} [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] {JA JB : Type}
  [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] (A : Un N p → JA → JA → N.C)
  (B : Un N q → JB → JB → N.C)

omit [TheoryLayer.Sets.Finite JA] in
theorem toM_rep (kp : Un N p) : toM (A kp) = repMatrix A (toMatrix N kp.val) :=
  (repMatrix_val A kp).symm

theorem mem_unitarySet_val (kp : Un N p) : toMatrix N kp.val ∈ unitarySet (Index N p) :=
  (unitary_iff_toMatrix N kp.val).1 kp.mem

omit [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] in
/-- The action of the book on `(A ⊗ V_p) ⊗ (B ⊗ V_q*)`, over `ℂ`. -/
theorem toM_plusAction (kp : Un N p) (kq : Un N q) :
    toM (plusAction A B kp kq) =
      kronC (tensRep (repMatrix A) (toMatrix N kp.val)) (tensRepDual (repMatrix B) (toMatrix N kq.val)) := by
  unfold plusAction tensRep tensRepDual
  rw [toM_kron, toM_kron, toM_kron, toM_rep A kp, toM_rep B kq, toM_conjMatrix]
  rfl

omit [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] in
/-- The action of the book on `(A ⊗ V_p*) ⊗ (B ⊗ V_q)`, over `ℂ`. -/
theorem toM_minusAction (kp : Un N p) (kq : Un N q) :
    toM (minusAction A B kp kq) =
      kronC (tensRepDual (repMatrix A) (toMatrix N kp.val)) (tensRep (repMatrix B) (toMatrix N kq.val)) := by
  unfold minusAction tensRep tensRepDual
  rw [toM_kron, toM_kron, toM_kron, toM_rep A kp, toM_rep B kq, toM_conjMatrix]
  rfl

omit [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB] in
theorem toM_kron_rep (kp : Un N p) (kq : Un N q) :
    toM (kron (A kp) (B kq)) = kronC (repMatrix A (toMatrix N kp.val)) (repMatrix B (toMatrix N kq.val)) := by
  rw [toM_kron, toM_rep A kp, toM_rep B kq]

end Actions

/-! ## Separation for one group -/

section Single

variable {n : N.Z} [TheoryLayer.Sets.Finite (Index N n)] {J : Type} [TheoryLayer.Sets.Finite J]
  (A : Un N n → J → J → N.C) (hA : IsRepresentationOfUn A) (hAi : IsIrreducible N A) {a : Weight N n}
  (hAw : HasHighestWeight A hA a) (i : Index N n) {JC : Type} [TheoryLayer.Sets.Finite JC]
  (C : Un N n → JC → JC → N.C) (hC : IsRepresentationOfUn C) (hCi : IsIrreducible N C)

include hAi hAw hCi in
/-- **The component of `A ⊗ V` of highest weight `a + e_i` is detected by intertwiners**: if `C` is irreducible with
highest weight `a + e_i` and `x ≠ 0` is fixed by the projector of the row `i`, then some matrix `φ` with
`φ (A(g) ⊗ g) = C(g) φ` for all unitary `g` has `φ x ≠ 0`. -/
theorem separation_plus (hCw : HasHighestWeight C hC (raise a i)) (x : Pair J (Index N n) → ℂ) (hx0 : x ≠ 0)
    (hPx : flat (plusProj (gen A) (wtZ a) i) *ᵥ x = x) :
    ∃ φ : Matrix JC (Pair J (Index N n)) ℂ,
      (∀ g ∈ unitarySet (Index N n), φ * tensRep (repMatrix A) g = repMatrix C g * φ) ∧ φ *ᵥ x ≠ 0 := by
  obtain ⟨G, v, hG, hGinv, h⟩ := exists_isUnitaryHWForm A hA hAi hAw
  obtain ⟨GC, hGC, hGCinv⟩ := exists_gram C hC hCi hCw
  obtain ⟨vC, hvC⟩ := hCw
  refine exists_intertwiner_plus (isContRep_repMatrix A hA) (isContRep_repMatrix C hC) (irreducible_C C hCi) hG hGC
    hGinv hGCinv h i (toVec_ne_zero hvC.1) (fun k => ?_)
    (fun k l hkl => raising_C C hC vC k l (hvC.2.2 k l ((index_lt_iff k l).1 hkl))) x hx0 hPx
  have h1 := weight_C C hC (raise a i) vC hvC.2.1 k
  have h2 : ((intEquiv N.Z (raise a i k) : ℤ) : ℂ) = (wtZ a k : ℂ) + if k = i then 1 else 0 := by
    rw [← wtZ_apply, wtZ_raise]
    split_ifs <;> simp
  rw [h2] at h1
  exact h1

include hAi hAw hCi in
/-- **The component of `A ⊗ V*` of highest weight `a − e_i` is detected by intertwiners.** -/
theorem separation_minus (hCw : HasHighestWeight C hC (lower a i)) (x : Pair J (Index N n) → ℂ) (hx0 : x ≠ 0)
    (hPx : flat (minusProj (gen A) (wtZ a) i) *ᵥ x = x) :
    ∃ φ : Matrix JC (Pair J (Index N n)) ℂ,
      (∀ g ∈ unitarySet (Index N n), φ * tensRepDual (repMatrix A) g = repMatrix C g * φ) ∧ φ *ᵥ x ≠ 0 := by
  obtain ⟨G, v, hG, hGinv, h⟩ := exists_isUnitaryHWForm A hA hAi hAw
  obtain ⟨GC, hGC, hGCinv⟩ := exists_gram C hC hCi hCw
  obtain ⟨vC, hvC⟩ := hCw
  refine exists_intertwiner_minus (isContRep_repMatrix A hA) (isContRep_repMatrix C hC) (irreducible_C C hCi) hG hGC
    hGinv hGCinv h i (toVec_ne_zero hvC.1) (fun k => ?_)
    (fun k l hkl => raising_C C hC vC k l (hvC.2.2 k l ((index_lt_iff k l).1 hkl))) x hx0 hPx
  have h1 := weight_C C hC (lower a i) vC hvC.2.1 k
  have h2 : ((intEquiv N.Z (lower a i k) : ℤ) : ℂ) = (wtZ a k : ℂ) - if k = i then 1 else 0 := by
    rw [← wtZ_apply, wtZ_lower]
    split_ifs <;> simp
  rw [h2] at h1
  exact h1

end Single

/-! ## B2 -/

section B2

variable {p q : N.Z} [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)] {JA JB : Type}
  [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]

/-- The common part of the two cases of B2: for idempotent matrices `X`, `Y` over the endomorphisms, representations
`ρ₁`, `ρ₂` on the two factors which commute with `flat X`, `flat Y` and whose intertwiners to `C`, `D` separate the
vectors fixed by `flat X`, `flat Y`: if every intertwiner of the book from `ρ₁ ⊗ ρ₂` to `C ⊗ D` kills `H`, then
`box X Y H = 0`. -/
theorem box_eq_zero_of_separation {X : Matrix (Index N p) (Index N p) (Module.End ℂ (JA → ℂ))}
    {Y : Matrix (Index N q) (Index N q) (Module.End ℂ (JB → ℂ))} (hXX : X * X = X) (hYY : Y * Y = Y)
    {JC JD : Type} [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD] (C : Un N p → JC → JC → N.C)
    (D : Un N q → JD → JD → N.C)
    (ρ₁ : Matrix (Index N p) (Index N p) ℂ → Matrix (Pair JA (Index N p)) (Pair JA (Index N p)) ℂ)
    (ρ₂ : Matrix (Index N q) (Index N q) ℂ → Matrix (Pair JB (Index N q)) (Pair JB (Index N q)) ℂ)
    (hXρ : ∀ g ∈ unitarySet (Index N p), flat X * ρ₁ g = ρ₁ g * flat X)
    (hYρ : ∀ g ∈ unitarySet (Index N q), flat Y * ρ₂ g = ρ₂ g * flat Y)
    (hsep₁ : ∀ x : Pair JA (Index N p) → ℂ, x ≠ 0 → flat X *ᵥ x = x →
      ∃ φ : Matrix JC (Pair JA (Index N p)) ℂ,
        (∀ g ∈ unitarySet (Index N p), φ * ρ₁ g = repMatrix C g * φ) ∧ φ *ᵥ x ≠ 0)
    (hsep₂ : ∀ y : Pair JB (Index N q) → ℂ, y ≠ 0 → flat Y *ᵥ y = y →
      ∃ φ : Matrix JD (Pair JB (Index N q)) ℂ,
        (∀ g ∈ unitarySet (Index N q), φ * ρ₂ g = repMatrix D g * φ) ∧ φ *ᵥ y ≠ 0)
    (act : Un N p → Un N q →
      Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C)
    (hact : ∀ kp kq, toM (act kp kq) = kronC (ρ₁ (toMatrix N kp.val)) (ρ₂ (toMatrix N kq.val)))
    (H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C)
    (hH : ∀ φ : Pair JC JD → Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C,
      (∀ kp kq, product φ (act kp kq) = product (kron (C kp) (D kq)) φ) → apply φ H = zero N) :
    box X Y (fun x => complexHom N (H x)) = 0 := by
  unfold box
  refine kronC_mulVec_eq_zero_of_separated (by rw [← flat_mul, hXX]) (by rw [← flat_mul, hYY])
    (fun φ : Matrix JC (Pair JA (Index N p)) ℂ => ∀ g ∈ unitarySet (Index N p), φ * ρ₁ g = repMatrix C g * φ)
    (fun φ : Matrix JD (Pair JB (Index N q)) ℂ => ∀ g ∈ unitarySet (Index N q), φ * ρ₂ g = repMatrix D g * φ)
    hsep₁ hsep₂ _ ?_
  intro φ₁ φ₂ h₁ h₂
  have hψ₁ : ∀ g ∈ unitarySet (Index N p), (φ₁ * flat X) * ρ₁ g = repMatrix C g * (φ₁ * flat X) := by
    intro g hg
    rw [Matrix.mul_assoc, hXρ g hg, ← Matrix.mul_assoc, h₁ g hg, Matrix.mul_assoc]
  have hψ₂ : ∀ g ∈ unitarySet (Index N q), (φ₂ * flat Y) * ρ₂ g = repMatrix D g * (φ₂ * flat Y) := by
    intro g hg
    rw [Matrix.mul_assoc, hYρ g hg, ← Matrix.mul_assoc, h₂ g hg, Matrix.mul_assoc]
  have h0 := hH (ofM N (kronC (φ₁ * flat X) (φ₂ * flat Y))) (fun kp kq => product_intertwiner _ _ _ (by
    rw [toM_ofM, hact, toM_kron_rep, kronC_mul, kronC_mul, hψ₁ _ (mem_unitarySet_val kp),
      hψ₂ _ (mem_unitarySet_val kq)]))
  have h1 := toM_apply_vec (ofM N (kronC (φ₁ * flat X) (φ₂ * flat Y))) H
  rw [h0, toM_ofM] at h1
  rw [← h1]
  funext x
  exact map_zero (complexHom N)

variable (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C) (hA : IsRepresentationOfUn A)
  (hB : IsRepresentationOfUn B) (hAi : IsIrreducible N A) (hBi : IsIrreducible N B) {a : Weight N p} {b : Weight N q}
  (hAw : HasHighestWeight A hA a) (hBw : HasHighestWeight B hB b)

include hAi hBi hAw hBw in
/-- **B2 (plus).** Let `H` be a vector of the book indexed by the pairs `((α, i'), (β, j'))`, an element of
`(A ⊗ V_p) ⊗ (B ⊗ V_q*)`. If every intertwiner `φ` from `plusAction A B` to `C ⊗ D`, for all irreducible `C`, `D`
with highest weights `a + e_i` and `b − e_j`, has `φ H = 0`, then the component of `H` in the eigenspaces of the rows
`i` and `j` vanishes: `box (plusProj (gen A) (wtZ a) i) (minusProj (gen B) (wtZ b) j) H = 0`. -/
theorem box_plus_eq_zero (i : Index N p) (j : Index N q)
    (H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C)
    (hH : ∀ (JC JD : Type) [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD] (C : Un N p → JC → JC → N.C)
      (D : Un N q → JD → JD → N.C) (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D),
      IsIrreducible N C → HasHighestWeight C hC (raise a i) →
      IsIrreducible N D → HasHighestWeight D hD (lower b j) →
      ∀ φ : Pair JC JD → Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C,
        (∀ kp kq, product φ (plusAction A B kp kq) = product (kron (C kp) (D kq)) φ) → apply φ H = zero N) :
    box (plusProj (gen A) (wtZ a) i) (minusProj (gen B) (wtZ b) j) (fun x => complexHom N (H x)) = 0 := by
  obtain ⟨GA, vA, -, -, hUA⟩ := exists_isUnitaryHWForm A hA hAi hAw
  obtain ⟨GB, vB, -, -, hUB⟩ := exists_isUnitaryHWForm B hB hBi hBw
  by_cases hi : IsPlus (wtZ a) i
  swap
  · rw [plusProj_eq_zero hUA hi]
    exact box_zero_left _ _
  by_cases hj : IsMinus (wtZ b) j
  swap
  · rw [minusProj_eq_zero hUB hj]
    exact box_zero_right _ _
  have ha : IsDominant a := (irreducibleHasHighestWeight N p JA A hA hAi).2.2 a hAw
  have hb : IsDominant b := (irreducibleHasHighestWeight N q JB B hB hBi).2.2 b hBw
  obtain ⟨JC, hJC, C, hC, hCi, hCw⟩ := (inferInstance : TheoryLayer.HighestWeight.Claims).highestWeightExists N p
    (raise a i) (isDominant_raise ha hi)
  obtain ⟨JD, hJD, D, hD, hDi, hDw⟩ := (inferInstance : TheoryLayer.HighestWeight.Claims).highestWeightExists N q
    (lower b j) (isDominant_lower hb hj)
  exact box_eq_zero_of_separation (plusProj_mul_self hUA hi) (minusProj_mul_self hUB hj) C D
    (tensRep (repMatrix A)) (tensRepDual (repMatrix B))
    (flat_plusProj_comm_group (isContRep_repMatrix A hA) (wtZ a) i)
    (flat_minusProj_comm_group (isContRep_repMatrix B hB) (wtZ b) j)
    (separation_plus A hA hAi hAw i C hC hCi hCw) (separation_minus B hB hBi hBw j D hD hDi hDw)
    (plusAction A B) (toM_plusAction A B) H (hH JC JD C D hC hD hCi hCw hDi hDw)

include hAi hBi hAw hBw in
/-- **B2 (minus).** Let `H` be a vector of the book indexed by the pairs `((α, i'), (β, j'))`, an element of
`(A ⊗ V_p*) ⊗ (B ⊗ V_q)`. If every intertwiner `φ` from `minusAction A B` to `C ⊗ D`, for all irreducible `C`, `D`
with highest weights `a − e_i` and `b + e_j`, has `φ H = 0`, then
`box (minusProj (gen A) (wtZ a) i) (plusProj (gen B) (wtZ b) j) H = 0`. -/
theorem box_minus_eq_zero (i : Index N p) (j : Index N q)
    (H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C)
    (hH : ∀ (JC JD : Type) [TheoryLayer.Sets.Finite JC] [TheoryLayer.Sets.Finite JD] (C : Un N p → JC → JC → N.C)
      (D : Un N q → JD → JD → N.C) (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D),
      IsIrreducible N C → HasHighestWeight C hC (lower a i) →
      IsIrreducible N D → HasHighestWeight D hD (raise b j) →
      ∀ φ : Pair JC JD → Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C,
        (∀ kp kq, product φ (minusAction A B kp kq) = product (kron (C kp) (D kq)) φ) → apply φ H = zero N) :
    box (minusProj (gen A) (wtZ a) i) (plusProj (gen B) (wtZ b) j) (fun x => complexHom N (H x)) = 0 := by
  obtain ⟨GA, vA, -, -, hUA⟩ := exists_isUnitaryHWForm A hA hAi hAw
  obtain ⟨GB, vB, -, -, hUB⟩ := exists_isUnitaryHWForm B hB hBi hBw
  by_cases hi : IsMinus (wtZ a) i
  swap
  · rw [minusProj_eq_zero hUA hi]
    exact box_zero_left _ _
  by_cases hj : IsPlus (wtZ b) j
  swap
  · rw [plusProj_eq_zero hUB hj]
    exact box_zero_right _ _
  have ha : IsDominant a := (irreducibleHasHighestWeight N p JA A hA hAi).2.2 a hAw
  have hb : IsDominant b := (irreducibleHasHighestWeight N q JB B hB hBi).2.2 b hBw
  obtain ⟨JC, hJC, C, hC, hCi, hCw⟩ := (inferInstance : TheoryLayer.HighestWeight.Claims).highestWeightExists N p
    (lower a i) (isDominant_lower ha hi)
  obtain ⟨JD, hJD, D, hD, hDi, hDw⟩ := (inferInstance : TheoryLayer.HighestWeight.Claims).highestWeightExists N q
    (raise b j) (isDominant_raise hb hj)
  exact box_eq_zero_of_separation (minusProj_mul_self hUA hi) (plusProj_mul_self hUB hj) C D
    (tensRepDual (repMatrix A)) (tensRep (repMatrix B))
    (flat_minusProj_comm_group (isContRep_repMatrix A hA) (wtZ a) i)
    (flat_plusProj_comm_group (isContRep_repMatrix B hB) (wtZ b) j)
    (separation_minus A hA hAi hAw i C hC hCi hCw) (separation_plus B hB hBi hBw j D hD hDi hDw)
    (minusAction A B) (toM_minusAction A B) H (hH JC JD C D hC hD hCi hCw hDi hDw)

include hAi hBi hAw hBw in
/-- **The components sum to the whole**, for `(A ⊗ V_p) ⊗ (B ⊗ V_q*)`: the sum of
`box (plusProj_i) (minusProj_j) H` over the rows `i` which may receive a box and `j` which may lose one is `H`. -/
theorem box_plus_minus_sum (H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → ℂ) :
    ∑ i ∈ Finset.univ.filter (IsPlus (wtZ a)), ∑ j ∈ Finset.univ.filter (IsMinus (wtZ b)),
      box (plusProj (gen A) (wtZ a) i) (minusProj (gen B) (wtZ b) j) H = H := by
  obtain ⟨GA, vA, -, -, hUA⟩ := exists_isUnitaryHWForm A hA hAi hAw
  obtain ⟨GB, vB, -, -, hUB⟩ := exists_isUnitaryHWForm B hB hBi hBw
  simp only [← box_sum_right, ← box_sum_left]
  rw [plusProj_sum hUA, minusProj_sum hUB, box_one]

include hAi hBi hAw hBw in
/-- **The components sum to the whole**, for `(A ⊗ V_p*) ⊗ (B ⊗ V_q)`. -/
theorem box_minus_plus_sum (H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → ℂ) :
    ∑ i ∈ Finset.univ.filter (IsMinus (wtZ a)), ∑ j ∈ Finset.univ.filter (IsPlus (wtZ b)),
      box (minusProj (gen A) (wtZ a) i) (plusProj (gen B) (wtZ b) j) H = H := by
  obtain ⟨GA, vA, -, -, hUA⟩ := exists_isUnitaryHWForm A hA hAi hAw
  obtain ⟨GB, vB, -, -, hUB⟩ := exists_isUnitaryHWForm B hB hBi hBw
  simp only [← box_sum_right, ← box_sum_left]
  rw [minusProj_sum hUA, plusProj_sum hUB, box_one]

end B2

end TheoryLayer.Proofs.DiscreteSeries.PieriBridge
