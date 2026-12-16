import Mathlib
import TheoryLayer.Books.HighestWeight
import TheoryLayer.Proofs.LieAlgebra
import TheoryLayer.Proofs.HighestWeight.Schur
import TheoryLayer.Proofs.HighestWeight.Raising

/-!
# Proofs for the book `TheoryLayer.Books.HighestWeight`

Untrusted proof code. The book assumes the claims of the book `LieAlgebra`; the assumption is provided from their
proofs (a scoped instance).

* **Powers.** The powers of `z` are computed in Mathlib's `ℂ` (`pw`), through the ring isomorphism `complexEquiv`;
  a sequence of powers is determined by induction on the integers, upwards and downwards.
* **Existence.** The index set `{1, …, n}` is numbered in increasing order (`exists_orderEquiv`). A dominant weight
  `w` is written as `w i = E + λ i` with a partition `λ` (given by its column multiplicities `κ`, `multOf`) and an
  integer `E`. The representation is `rep`: the Schur matrix of the compact edition of the proof of the Riemann
  hypothesis, twisted by the `E`-th power of the determinant (`weylMat`, in the file `HighestWeight/Schur.lean`),
  with entries carried back to the book's complex numbers. It is a representation (`rep_isRepresentation`), it is
  irreducible (`rep_irreducible`, from `weylMat_irreducible`), and the basis vector of the tableau of the weight of
  the partition is a weight vector of weight `w` (`isWeightVector_highest`). It is killed by the raising operators
  (`complexDerivative_highest`): the complexified derivative of `rep` is the complex derivative of `weylMat` at `1`
  (`complexDerivative_eq` of `TheoryLayer.Proofs.LieAlgebra`), and its column at the highest tableau vanishes on
  `E_{ij}`, `i < j` (`weylDeriv_single`, in the file `HighestWeight/Raising.lean`: equivariance under the diagonal
  matrices and dominance of the weights of the tableaux).
-/

noncomputable section

namespace TheoryLayer.Proofs.HighestWeight

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval)
open TheoryLayer.LinearAlgebra (identity product apply)
open TheoryLayer.UnitaryGroup (conj adjoint unitary U unitaryGroup matrixSpace unitarySpace)
open TheoryLayer.Topology (functionSpace complexSpace)
open TheoryLayer.Representations (IsRepresentation IsIrreducible zero)
open TheoryLayer.LieAlgebra (complexDerivative)
open TheoryLayer.HighestWeight (Index Weight IsDominant IsPowers diagonalAt elementary Un IsRepresentationOfUn
  IsWeightVector)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup1
open TheoryLayer.Proofs.UnitaryGroup2
open TheoryLayer.Proofs.Topology1 (toMathlib continuous_iff)
open TheoryLayer.Proofs.Topology2
open scoped TheoryLayer.Proofs.Topology2
open TheoryLayer.Proofs.Representations
open TheoryLayer.Proofs.LieAlgebra (complexDerivative_eq complexHom_symm)
open Classical

/-- The claims of `Representations` hold. -/
scoped instance assumeRepresentations : TheoryLayer.Representations.Claims :=
  TheoryLayer.Proofs.Representations.claims

/-- The assumption of the book `HighestWeight`: the claims of `LieAlgebra` hold. -/
scoped instance assumeLieAlgebra : TheoryLayer.LieAlgebra.Claims :=
  TheoryLayer.Proofs.LieAlgebra.claims

/-! ## Powers -/

section Powers

variable (N : NumberSystem)

theorem complexEquiv_apply (z : N.C) : complexEquiv N z = complexHom N z := rfl

/-- The powers of `z`: `pw N z k` is `z ^ k`, computed in `ℂ`. -/
noncomputable def pw (z : N.C) (k : N.Z) : N.C := (complexEquiv N).symm (complexEquiv N z ^ intEquiv N.Z k)

variable {N}

theorem isPowers_iff (z : N.C) (q : N.Z → N.C) : IsPowers z q ↔ q 0 = 1 ∧ ∀ k : N.Z, q (k + 1) = q k * z :=
  Iff.rfl

theorem isPowers_pw (z : N.C) (hz : z ≠ 0) : IsPowers z (pw N z) := by
  have hz' : complexEquiv N z ≠ 0 := fun h => hz ((map_eq_zero_iff _ (complexEquiv N).injective).1 h)
  rw [isPowers_iff]
  constructor
  · rw [pw, map_zero, zpow_zero, map_one]
  · intro k
    rw [pw, pw, map_add, map_one, zpow_add_one₀ hz', map_mul, RingEquiv.symm_apply_apply]

theorem isPowers_unique (z : N.C) (hz : z ≠ 0) (q q' : N.Z → N.C) (h : IsPowers z q) (h' : IsPowers z q') :
    q = q' := by
  rw [isPowers_iff] at h h'
  have hz' : complexEquiv N z ≠ 0 := fun h => hz ((map_eq_zero_iff _ (complexEquiv N).injective).1 h)
  have key : ∀ m : ℤ, q (m : N.Z) = q' (m : N.Z) := by
    intro m
    induction m using Int.induction_on with
    | zero => rw [Int.cast_zero, h.1, h'.1]
    | succ m ih => rw [Int.cast_add, Int.cast_one, h.2, h'.2, ih]
    | pred m ih =>
      have h1 := h.2 ((-(m : ℤ) - 1 : ℤ) : N.Z)
      have h2 := h'.2 ((-(m : ℤ) - 1 : ℤ) : N.Z)
      have h3 : (((-(m : ℤ) - 1 : ℤ) : N.Z) + 1) = ((-(m : ℤ) : ℤ) : N.Z) := by push_cast; ring
      rw [h3] at h1 h2
      rw [ih, h2] at h1
      apply (complexEquiv N).injective
      have h4 := congrArg (complexEquiv N) h1
      rw [map_mul, map_mul] at h4
      exact (mul_right_cancel₀ hz' h4).symm
  funext k
  have hk : k = ((intEquiv N.Z k : ℤ) : N.Z) := ((intEquiv N.Z).symm_apply_apply k).symm
  rw [hk]
  exact key _

theorem powersExistUnique : TheoryLayer.HighestWeight.PowersExistUnique := by
  intro N z hz
  exact ⟨pw N z, isPowers_pw z hz, fun q hq => isPowers_unique z hz q _ hq (isPowers_pw z hz)⟩

end Powers

/-! ## The representation -/

section Rep

variable (N : NumberSystem) {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] (κ : Unit → ℕ → ℕ) (E : ℤ)

/-- The index type of the Schur module is finite in the sense of the book. -/
instance finiteIdx : TheoryLayer.Sets.Finite (Idx I κ) := finite_of_mathlib _

/-- **The representation**: the twisted Schur matrix of a matrix over the book's complex numbers. -/
noncomputable def rep (g : I → I → N.C) : Idx I κ → Idx I κ → N.C :=
  fun i j => (complexEquiv N).symm (weylMat κ E (toMatrix N g) i j)

omit [TheoryLayer.Sets.Finite I] in
theorem toMatrix_rep (g : I → I → N.C) : toMatrix N (rep N κ E g) = weylMat κ E (toMatrix N g) := by
  ext i j
  rw [toMatrix_apply, rep, ← complexEquiv_apply, RingEquiv.apply_symm_apply]

omit [TheoryLayer.Sets.Finite I] in
theorem rep_identity : rep N κ E (identity I) = identity (Idx I κ) := by
  apply toMatrix_injective N
  rw [toMatrix_rep, toMatrix_identity, weylMat_one, toMatrix_identity]

theorem rep_product (g h : I → I → N.C) :
    rep N κ E (product g h) = product (rep N κ E g) (rep N κ E h) := by
  apply toMatrix_injective N
  rw [toMatrix_rep, toMatrix_product, weylMat_mul, toMatrix_product, toMatrix_rep, toMatrix_rep]

theorem det_unitaryMap_ne_zero (g : U N I) : (unitaryMap N I g).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse ((unitary_iff_toMatrix N g.val).1 g.mem)

theorem rep_continuous :
    @TheoryLayer.Topology.Continuous (U N I) (Idx I κ → Idx I κ → N.C) (unitarySpace N I)
      (matrixSpace N (Idx I κ)) (fun g => rep N κ E g.val) := by
  rw [@continuous_iff _ _ (unitarySpace N I) (matrixSpace N (Idx I κ)), toMathlib_unitarySpace]
  show @_root_.Continuous _ _ (TopologicalSpace.induced (unitaryMap N I) inferInstance)
    (@toMathlib _ (@functionSpace _ (Idx I κ) (Idx I κ → N.C) (@functionSpace _ (Idx I κ) N.C (complexSpace N)))) _
  rw [@toMathlib_functionSpace (Idx I κ) (Idx I κ → N.C) (@functionSpace _ (Idx I κ) N.C (complexSpace N)),
    @toMathlib_functionSpace (Idx I κ) N.C (complexSpace N), toMathlib_complexSpace]
  let τ : _root_.TopologicalSpace (U N I) := TopologicalSpace.induced (unitaryMap N I) inferInstance
  let σ : _root_.TopologicalSpace N.C := TopologicalSpace.induced (complexMap N.R) inferInstance
  have hΦ : _root_.Continuous (unitaryMap N I) := continuous_induced_dom
  refine continuous_pi fun i => continuous_pi fun j => continuous_induced_rng.2 ?_
  have he : (complexMap N.R ∘ fun g : U N I => rep N κ E g.val i j) =
      fun g => weylMat κ E (unitaryMap N I g) i j := by
    funext g
    exact congrFun (congrFun (toMatrix_rep N κ E g.val) i) j
  rw [he]
  exact (continuous_weylMat κ E (unitaryMap N I) hΦ (det_unitaryMap_ne_zero N)).matrix_elem i j

/-- **`rep` is a representation of the unitary group.** -/
theorem rep_isRepresentation :
    @IsRepresentation _ N (U N I) (Idx I κ) _ (unitaryGroup N I) (unitarySpace N I)
      (fun g => rep N κ E g.val) := by
  refine @IsRepresentation.mk _ N (U N I) (Idx I κ) _ (unitaryGroup N I) (unitarySpace N I) _ ?_ ?_
    (rep_continuous N κ E)
  · show rep N κ E ((unitaryGroup N I).one).val = identity _
    rw [one_val, rep_identity]
  · intro g h
    show rep N κ E ((unitaryGroup N I).mul g h).val = product (rep N κ E g.val) (rep N κ E h.val)
    rw [mul_val, rep_product]

end Rep

/-! ## Irreducibility -/

section Irreducible

variable (N : NumberSystem) {I : Type} [TheoryLayer.Sets.Finite I] [Fintype I] (κ : Unit → ℕ → ℕ) (E : ℤ)

/-- A subspace over the book's complex numbers as a subspace over `ℂ`. -/
def pullSub {J : Type} (S : Submodule N.C (J → N.C)) : Submodule ℂ (J → ℂ) where
  carrier := {v | (fun j => (complexEquiv N).symm (v j)) ∈ S}
  add_mem' := by
    intro v w hv hw
    have h := S.add_mem hv hw
    have he : (fun j => (complexEquiv N).symm ((v + w) j)) =
        (fun j => (complexEquiv N).symm (v j)) + fun j => (complexEquiv N).symm (w j) := by
      funext j; exact map_add _ _ _
    show (fun j => (complexEquiv N).symm ((v + w) j)) ∈ S
    rw [he]; exact h
  zero_mem' := by
    have he : (fun j : J => (complexEquiv N).symm ((0 : J → ℂ) j)) = 0 := by
      funext j; exact map_zero _
    show (fun j : J => (complexEquiv N).symm ((0 : J → ℂ) j)) ∈ S
    rw [he]; exact S.zero_mem
  smul_mem' := by
    intro c v hv
    have h := S.smul_mem ((complexEquiv N).symm c) hv
    have he : (fun j => (complexEquiv N).symm ((c • v) j)) =
        (complexEquiv N).symm c • fun j => (complexEquiv N).symm (v j) := by
      funext j; exact map_mul _ _ _
    show (fun j => (complexEquiv N).symm ((c • v) j)) ∈ S
    rw [he]; exact h

theorem mem_pullSub {J : Type} (S : Submodule N.C (J → N.C)) (v : J → ℂ) :
    v ∈ pullSub N S ↔ (fun j => (complexEquiv N).symm (v j)) ∈ S := Iff.rfl

/-- **`rep` is irreducible.** -/
theorem rep_irreducible : IsIrreducible N (fun g : U N I => rep N κ E g.val) := by
  rw [isIrreducible_iff]
  refine ⟨?_, fun S hS => ?_⟩
  · obtain ⟨j⟩ := (inferInstance : Nonempty (Idx I κ))
    refine ⟨fun _ => 1, 0, fun h => ?_⟩
    exact (TheoryLayer.Fields.Field.isField (K := N.C)).zero_ne_one (congrFun h j).symm
  · have h := weylMat_irreducible κ E (pullSub N S) (fun M hM v hv => by
      obtain ⟨A, rfl⟩ := toMatrix_surjective N M
      have hA : unitary N I A := (unitary_iff_toMatrix N A).2 hM
      have h1 := hS ⟨A, hA⟩ _ hv
      rw [mem_pullSub]
      have he : (fun j => (complexEquiv N).symm (Matrix.mulVec (weylMat κ E (toMatrix N A)) v j)) =
          Matrix.mulVec (Matrix.of (rep N κ E A)) (fun j => (complexEquiv N).symm (v j)) := by
        funext j
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
        rfl
      rw [he]
      exact h1)
    rcases h with h | h
    · left
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      have h1 : (fun j => complexEquiv N (u j)) ∈ pullSub N S := by
        rw [mem_pullSub]
        simpa using hu
      rw [h, Submodule.mem_bot] at h1
      funext j
      exact (map_eq_zero_iff _ (complexEquiv N).injective).1 (congrFun h1 j)
    · right
      refine Submodule.eq_top_iff'.2 fun u => ?_
      have h1 : (fun j => complexEquiv N (u j)) ∈ pullSub N S := h ▸ Submodule.mem_top
      rw [mem_pullSub] at h1
      simpa using h1

end Irreducible

/-! ## Weights -/

section Weights

variable {N : NumberSystem} {n : N.Z} [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)]
  (κ : Unit → ℕ → ℕ) (E : ℤ)

omit [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)] in
theorem toMatrix_diagonalAt (i : Index N n) (z : N.C) :
    toMatrix N (diagonalAt i z) = Matrix.diagonal fun a => if a = i then complexEquiv N z else 1 := by
  ext a b
  rw [toMatrix_apply, Matrix.diagonal_apply]
  simp only [diagonalAt]
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · simp [hai, complexEquiv_apply]
    · simp [hai]
      exact map_one (complexHom N)
  · have : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
    simp [hab, this]
    exact map_zero (complexHom N)

theorem unit_of_diagonalAt (i : Index N n) (z : N.C) (t : Un N n) (ht : t.val = diagonalAt i z) :
    star (complexEquiv N z) * complexEquiv N z = 1 := by
  have h := (unitary_iff_toMatrix N t.val).1 t.mem
  rw [ht, toMatrix_diagonalAt] at h
  have h1 := congrFun (congrFun h i) i
  simpa [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose] using h1

theorem unitary_diagonalAt (i : Index N n) (u : ℂ) (hu : star u * u = 1) :
    unitary N (Index N n) (diagonalAt i ((complexEquiv N).symm u)) := by
  rw [unitary_iff_toMatrix, toMatrix_diagonalAt, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  by_cases ha : a = i
  · have hu' : (starRingEnd ℂ) u * u = 1 := hu
    simp [ha, hu']
  · simp [ha]

/-- **`rep` of a diagonal unitary matrix is diagonal.** -/
theorem rep_diagonalAt (i : Index N n) (z : N.C) (t : Un N n) (ht : t.val = diagonalAt i z) :
    rep N κ E t.val = fun j j' : Idx (Index N n) κ =>
      if j = j' then (complexEquiv N).symm (complexEquiv N z ^ (E + (tableauWeight j () i : ℤ))) else 0 := by
  have hz : complexEquiv N z ≠ 0 := right_ne_zero_of_mul_eq_one (unit_of_diagonalAt i z t ht)
  funext j j'
  rw [rep, ht, toMatrix_diagonalAt, weylMat_diagonal, Matrix.diagonal_apply]
  by_cases h : j = j'
  · subst h
    simp only [↓reduceIte]
    congr 1
    simp only [ite_pow, one_pow, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [zpow_add₀ hz, zpow_natCast]
  · simp only [h, ↓reduceIte, map_zero]

theorem apply_rep_diagonalAt (i : Index N n) (z : N.C) (t : Un N n) (ht : t.val = diagonalAt i z)
    (v : Idx (Index N n) κ → N.C) :
    apply (rep N κ E t.val) v = fun j =>
      (complexEquiv N).symm (complexEquiv N z ^ (E + (tableauWeight j () i : ℤ))) * v j := by
  rw [apply_eq, rep_diagonalAt κ E i z t ht]
  funext j
  simp [Matrix.mulVec, dotProduct]

/-- **The weight vectors of `rep`**, in terms of complex numbers of absolute value `1`. -/
theorem isWeightVector_iff (m : Weight N n) (v : Idx (Index N n) κ → N.C) :
    IsWeightVector (fun g : Un N n => rep N κ E g.val) m v ↔
      ∀ (i : Index N n) (u : ℂ), star u * u = 1 → ∀ j,
        u ^ (E + (tableauWeight j () i : ℤ)) * complexEquiv N (v j) =
          u ^ intEquiv N.Z (m i) * complexEquiv N (v j) := by
  constructor
  · intro h i u hu j
    have hne : (complexEquiv N).symm u ≠ 0 := by
      intro h0
      have : u = 0 := by simpa using congrArg (complexEquiv N) h0
      exact right_ne_zero_of_mul_eq_one hu this
    have h1 := h i ((complexEquiv N).symm u) ⟨_, unitary_diagonalAt i u hu⟩ (pw N ((complexEquiv N).symm u)) rfl
      (isPowers_pw _ hne)
    rw [apply_rep_diagonalAt κ E i _ _ rfl] at h1
    have h2 : complexEquiv N ((complexEquiv N).symm
          (complexEquiv N ((complexEquiv N).symm u) ^ (E + (tableauWeight j () i : ℤ))) * v j) =
        complexEquiv N (pw N ((complexEquiv N).symm u) (m i) * v j) :=
      congrArg (complexEquiv N) (congrFun h1 j)
    rw [map_mul, map_mul, pw] at h2
    simp only [RingEquiv.apply_symm_apply] at h2
    exact h2
  · intro h i z t q ht hq
    have hu := unit_of_diagonalAt i z t ht
    have hz : z ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero] at hu
      exact zero_ne_one hu
    have hq' : q = pw N z := isPowers_unique z hz q _ hq (isPowers_pw z hz)
    show apply (rep N κ E t.val) v = fun j => q (m i) * v j
    rw [apply_rep_diagonalAt κ E i z t ht, hq']
    funext j
    apply (complexEquiv N).injective
    rw [map_mul, map_mul, pw, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact h i _ hu j

/-- **The highest vector**: the basis vector of the tableau `l` of the weight of the partition is a weight vector
of weight `w`. -/
theorem isWeightVector_highest (e : Index N n ≃ Fin (Fintype.card (Index N n))) (w : Weight N n)
    (hw : ∀ a, w a = (intEquiv N.Z).symm (E + (part (Index N n) κ (e a) : ℤ))) (l : Idx (Index N n) κ)
    (hl : ∀ a, tableauWeight l () a = part (Index N n) κ (e a)) :
    IsWeightVector (fun g : Un N n => rep N κ E g.val) w (Pi.single l 1) := by
  rw [isWeightVector_iff]
  intro i u hu j'
  by_cases h : j' = l
  · subst h
    rw [hw, hl, OrderRingIso.apply_symm_apply]
  · rw [Pi.single_eq_of_ne h, map_zero, mul_zero, mul_zero]

omit [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)] in
theorem toMatrix_elementary (i j : Index N n) : toMatrix N (elementary i j) = Matrix.single i j 1 := by
  ext a b
  rw [toMatrix_apply, Matrix.single_apply]
  simp only [elementary]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte]
    exact map_one (complexHom N)
  · have h' : ¬ (i = a ∧ j = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    simp only [h, h', ↓reduceIte]
    exact map_zero (complexHom N)

/-- **The raising operators kill the highest vector.** -/
theorem complexDerivative_highest (e : Index N n ≃ Fin (Fintype.card (Index N n)))
    (he : ∀ a b : Index N n, e a < e b ↔ a.val < b.val) (l : Idx (Index N n) κ)
    (hl : ∀ a, tableauWeight l () a = part (Index N n) κ (e a)) (i j : Index N n) (hij : i.val < j.val) :
    apply (complexDerivative (fun g : Un N n => rep N κ E g.val) (rep_isRepresentation N κ E) (elementary i j))
      (Pi.single l 1) = zero N := by
  have hD := complexDerivative_eq (fun g : Un N n => rep N κ E g.val) (rep_isRepresentation N κ E)
    (weylMat κ E) _ (hasFDerivAt_weylMat κ E) (fun g => toMatrix_rep N κ E g.val) (elementary i j)
  rw [toMatrix_elementary] at hD
  rw [apply_eq]
  funext k
  rw [Matrix.mulVec_single_one]
  show complexDerivative _ _ (elementary i j) k l = 0
  have h1 := congrFun (congrFun hD k) l
  rw [toMatrix_apply, weylDeriv_single κ E e l hl i j ((he i j).2 hij) k] at h1
  exact (map_eq_zero_iff _ (complexEquiv N).injective).1 h1

end Weights

/-! ## The claims -/

/-- An order preserving numbering of the index set `{1, …, n}`. -/
theorem exists_orderEquiv (N : NumberSystem) (n : N.Z) [Fintype (Index N n)] :
    ∃ e : Index N n ≃ Fin (Fintype.card (Index N n)), ∀ a b : Index N n, e a < e b ↔ a.val < b.val := by
  let f : Index N n → ℤ := fun a => intEquiv N.Z a.val
  have hf : Function.Injective f := fun a b h => Elem.ext' ((intEquiv N.Z).injective h)
  let _ : LinearOrder (Index N n) := LinearOrder.lift' f hf
  let e₀ : Fin (Fintype.card (Index N n)) ≃o Index N n := Fintype.orderIsoFinOfCardEq (Index N n) rfl
  refine ⟨e₀.symm.toEquiv, fun a b => ?_⟩
  show e₀.symm a < e₀.symm b ↔ _
  rw [OrderIso.lt_iff_lt]
  show f a < f b ↔ _
  exact map_lt_map_iff (intEquiv N.Z)

theorem highestWeightExists : TheoryLayer.HighestWeight.HighestWeightExists := by
  intro N n hfin w hw
  have := finite_of_finite (Index N n)
  let _ : Fintype (Index N n) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_orderEquiv N n
  let c := Fintype.card (Index N n)
  let F : ℕ → ℤ := fun x => if h : x < c then intEquiv N.Z (w (e.symm ⟨x, h⟩)) else 0
  have hF : ∀ x, x + 1 < c → F (x + 1) ≤ F x := by
    intro x hx
    have hx' : x < c := by omega
    simp only [F, hx, hx', ↓reduceDIte]
    have h1 : (e.symm ⟨x, hx'⟩).val < (e.symm ⟨x + 1, hx⟩).val := by
      rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Fin.mk_lt_mk.2 (Nat.lt_succ_self x)
    have h2 : w (e.symm ⟨x + 1, hx⟩) ≤ w (e.symm ⟨x, hx'⟩) := hw _ _ h1
    exact (map_le_map_iff (intEquiv N.Z)).2 h2
  let κ := multOf c F
  let E := F (c - 1)
  have hw' : ∀ a, w a = (intEquiv N.Z).symm (E + (part (Index N n) κ (e a) : ℤ)) := by
    intro a
    have hlt : (e a : ℕ) < c := (e a).isLt
    have h1 := sum_multOf c F hF (c - 1 - e a) (e a) (by omega)
    rw [← part_eq] at h1
    have h2 : F (e a) = intEquiv N.Z (w a) := by simp [F, hlt]
    rw [← h1, h2, OrderRingIso.symm_apply_apply]
  obtain ⟨l, hl⟩ := exists_highest_index κ e
  refine ⟨Idx (Index N n) κ, finiteIdx κ, fun g => rep N κ E g.val, rep_isRepresentation N κ E,
    rep_irreducible N κ E, Pi.single l 1, ?_, isWeightVector_highest κ E e w hw' l hl,
    fun i j hij => complexDerivative_highest κ E e he l hl i j hij⟩
  intro h
  have h1 := congrFun h l
  rw [Pi.single_eq_same] at h1
  exact (TheoryLayer.Fields.Field.isField (K := N.C)).zero_ne_one h1.symm

/- The claims of the book are assembled in `HighestWeight/Unique.lean`, after the proof of uniqueness. -/

end TheoryLayer.Proofs.HighestWeight
