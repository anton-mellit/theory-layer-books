import Mathlib
import TheoryLayer.Proofs.HighestWeight
import TheoryLayer.Proofs.HighestWeight.Intertwiner

/-!
# Uniqueness of the irreducible representation with a given highest weight

Untrusted proof code for the conjecture `HighestWeightUnique` of the book `TheoryLayer.Books.HighestWeight`. The
book's representation `ρ` becomes the continuous representation `repMatrix ρ` of Mathlib's unitary matrices, and its
complexified derivative is Mathlib's `dC (repMatrix ρ)` (`toMatrix_complexDerivative`). In these terms:

* irreducibility says that every complex subspace invariant under all `repMatrix ρ g` is `⊥` or `⊤` (`irreducible_C`);
* a highest weight vector `v` of weight `w` gives the complex vector `toVec v` with `dρ(E_{kk}) v = w_k v`, by
  differentiating the character of the torus `t ↦ ρ(exp(t i E_{kk}))` (`weight_C`), and `dρ(E_{ij}) v = 0` for
  `i < j` (`raising_C`).

The helper `TheoryLayer.Proofs.HighestWeight.Intertwiner` gives a non-zero intertwiner (`exists_intertwiner`), and
Schur's lemma (the claim `SchurZeroOrInvertible`, proved in `TheoryLayer.Proofs.Representations`) makes it invertible.
-/

namespace TheoryLayer.Proofs.HighestWeight

open TheoryLayer.Numbers (NumberSystem)
open TheoryLayer.Sets (Elem)
open TheoryLayer.LinearAlgebra (apply)
open TheoryLayer.Representations (IsIrreducible IsIntertwiner AreIsomorphic zero)
open TheoryLayer.LieAlgebra (complexDerivative)
open TheoryLayer.HighestWeight (Index Weight diagonalAt elementary Un IsRepresentationOfUn IsWeightVector)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2
open TheoryLayer.Proofs.Representations (isIrreducible_iff isIntertwiner_iff complexEquiv zero_eq)
open TheoryLayer.Proofs.LieAlgebra (repMatrix repMatrix_toU repMatrix_val isContRep_repMatrix
  toMatrix_complexDerivative toU toMatrix_toU unitarySet dC expCurve expCurve_mem)
open scoped Matrix

section Bridge

variable {N : NumberSystem} {J : Type}

/-- A vector over the book's complex numbers as a vector over `ℂ`. -/
noncomputable def toVec (v : J → N.C) : J → ℂ := fun j => complexEquiv N (v j)

theorem toVec_injective : Function.Injective (toVec (N := N) (J := J)) := fun v v' h => by
  funext j
  exact (complexEquiv N).injective (congrFun h j)

theorem mulVec_toVec {I : Type} [Fintype I] (A : I → I → N.C) (v : I → N.C) :
    toMatrix N A *ᵥ toVec v = toVec (Matrix.of A *ᵥ v) := by
  funext j
  exact (RingHom.map_mulVec (complexHom N) (Matrix.of A) v j).symm

theorem toVec_ne_zero {v : J → N.C} (hv : ¬ v = zero N) : toVec v ≠ 0 := by
  intro h
  apply hv
  funext j
  exact (map_eq_zero_iff _ (complexEquiv N).injective).1 (congrFun h j)

variable {n : N.Z} [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)] [DecidableEq (Index N n)]
  [TheoryLayer.Sets.Finite J] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **Irreducibility in terms of Mathlib**: a complex subspace invariant under all unitary matrices is `⊥` or `⊤`. -/
theorem irreducible_C (ρ : Un N n → J → J → N.C) (h : IsIrreducible N ρ) :
    ∀ S : Submodule ℂ (J → ℂ), (∀ g ∈ unitarySet (Index N n), ∀ u ∈ S, repMatrix ρ g *ᵥ u ∈ S) →
      S = ⊥ ∨ S = ⊤ := by
  obtain ⟨_, hirr⟩ := (isIrreducible_iff N ρ).1 h
  intro S hS
  let S' : Submodule N.C (J → N.C) :=
    { carrier := {u | toVec u ∈ S}
      add_mem' := fun {u u'} hu hu' => by
        have e : toVec (u + u') = toVec u + toVec u' := funext fun j => map_add _ _ _
        show toVec (u + u') ∈ S
        rw [e]
        exact S.add_mem hu hu'
      zero_mem' := by
        have e : toVec (0 : J → N.C) = 0 := funext fun j => map_zero _
        show toVec (0 : J → N.C) ∈ S
        rw [e]
        exact S.zero_mem
      smul_mem' := fun c u hu => by
        have e : toVec (c • u) = complexEquiv N c • toVec u := funext fun j => map_mul _ _ _
        show toVec (c • u) ∈ S
        rw [e]
        exact S.smul_mem _ hu }
  have hmem : ∀ u, u ∈ S' ↔ toVec u ∈ S := fun u => Iff.rfl
  have hsurj : ∀ u : J → ℂ, toVec (fun j => (complexEquiv N).symm (u j)) = u := fun u =>
    funext fun j => (complexEquiv N).apply_symm_apply (u j)
  rcases hirr S' (fun g u hu => by
      rw [hmem, ← mulVec_toVec, ← repMatrix_val]
      exact hS _ ((unitary_iff_toMatrix N g.val).1 g.mem) _ hu) with h | h
  · left
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have h1 : (fun j => (complexEquiv N).symm (u j)) ∈ S' := by rw [hmem, hsurj]; exact hu
    rw [h, Submodule.mem_bot] at h1
    rw [← hsurj u, h1]
    funext j
    exact map_zero _
  · right
    refine Submodule.eq_top_iff'.2 fun u => ?_
    have h1 : (fun j => (complexEquiv N).symm (u j)) ∈ S' := h ▸ Submodule.mem_top
    rw [hmem, hsurj] at h1
    exact h1

/-- **The weight of a weight vector, on the Lie algebra**: `dρ(E_{kk}) v = m_k v`. -/
theorem weight_C (ρ : Un N n → J → J → N.C) (hρ : IsRepresentationOfUn ρ) (m : Weight N n) (v : J → N.C)
    (hv : IsWeightVector ρ m v) (k : Index N n) :
    dC (repMatrix ρ) (E k k) *ᵥ toVec v = ((intEquiv N.Z (m k) : ℤ) : ℂ) • toVec v := by
  refine dC_single_mulVec_of_torus (isContRep_repMatrix ρ hρ) k _ _ fun t => ?_
  have hm := expCurve_mem (isSkew_I_E k) t
  set z : N.C := (complexEquiv N).symm (Complex.exp (t * Complex.I))
  have hz' : complexEquiv N z = Complex.exp (t * Complex.I) := (complexEquiv N).apply_symm_apply _
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hz'
    exact Complex.exp_ne_zero _ hz'.symm
  have hval : (toU N hm).val = diagonalAt k z := by
    apply toMatrix_injective N
    rw [toMatrix_toU, toMatrix_diagonalAt, expCurve_I_E, hz']
    ext a b
    by_cases hab : a = b <;> by_cases hak : a = k <;> simp [Matrix.diagonal_apply, hab, hak]
  have h1 := hv k z (toU N hm) (pw N z) hval (isPowers_pw z hz)
  rw [repMatrix_toU ρ hm, mulVec_toVec, ← apply_eq, h1]
  funext j
  have hmul : ∀ a b : N.C, TheoryLayer.Numbers.Arithmetic.mul a b = a * b := fun _ _ => rfl
  simp only [toVec, Pi.smul_apply, smul_eq_mul, hmul, map_mul, pw, RingEquiv.apply_symm_apply, hz']
  rw [← Complex.exp_int_mul]

/-- **The raising operators on the Lie algebra side.** -/
theorem raising_C (ρ : Un N n → J → J → N.C) (hρ : IsRepresentationOfUn ρ) (v : J → N.C) (i j : Index N n)
    (h : apply (complexDerivative ρ hρ (elementary i j)) v = zero N) :
    dC (repMatrix ρ) (E i j) *ᵥ toVec v = 0 := by
  have e := toMatrix_complexDerivative ρ hρ (elementary i j)
  rw [toMatrix_elementary] at e
  have h2 : toMatrix N (complexDerivative ρ hρ (elementary i j)) *ᵥ toVec v = 0 := by
    rw [mulVec_toVec, ← apply_eq, h]
    funext j
    exact map_zero _
  rw [e] at h2
  convert h2 using 3
  ext a b
  by_cases hab : i = a ∧ j = b <;> simp [E, hab]

end Bridge

/-- **Uniqueness of the highest weight representation**: two irreducible representations of `U(n)` with highest
weight vectors of the same weight are isomorphic. -/
theorem highestWeightUnique [TheoryLayer.LieAlgebra.Claims] : TheoryLayer.HighestWeight.HighestWeightUnique := by
  classical
  intro N n _ J J' _ _ ρ ρ' hρ hρ' w hirr ⟨v, hv0, hvw, hvr⟩ hirr' ⟨v', hv0', hvw', hvr'⟩
  have := finite_of_finite J
  have := finite_of_finite J'
  have := finite_of_finite (Index N n)
  let := Fintype.ofFinite J
  let := Fintype.ofFinite J'
  let := Fintype.ofFinite (Index N n)
  let f : Index N n → ℤ := fun a => intEquiv N.Z a.val
  have hf : Function.Injective f := fun a b h => Elem.ext' ((intEquiv N.Z).injective h)
  have hflt : ∀ a b : Index N n, f a < f b → a.val < b.val := fun a b h => (map_lt_map_iff (intEquiv N.Z)).1 h
  obtain ⟨M, hM0, hM⟩ := exists_intertwiner (isContRep_repMatrix ρ hρ) (isContRep_repMatrix ρ' hρ')
    (irreducible_C ρ hirr) (irreducible_C ρ' hirr') f hf (fun k => ((intEquiv N.Z (w k) : ℤ) : ℂ))
    (toVec v) (toVec v') (toVec_ne_zero hv0) (toVec_ne_zero hv0') (weight_C ρ hρ w v hvw)
    (weight_C ρ' hρ' w v' hvw') (fun i j h => raising_C ρ hρ v i j (hvr i j (hflt i j h)))
    (fun i j h => raising_C ρ' hρ' v' i j (hvr' i j (hflt i j h)))
  let A : J' → J → N.C := fun i j => (complexEquiv N).symm (M i j)
  have hA : IsIntertwiner N ρ ρ' A := by
    rw [isIntertwiner_iff]
    intro g
    have h := hM _ ((unitary_iff_toMatrix N g.val).1 g.mem)
    rw [repMatrix_val, repMatrix_val] at h
    have e1 : Matrix.of A = M.map (complexEquiv N).symm.toRingHom := rfl
    have e2 : ∀ {K : Type} (B : K → K → N.C), Matrix.of B = (toMatrix N B).map (complexEquiv N).symm.toRingHom := by
      intro K B
      ext a b
      exact ((complexEquiv N).symm_apply_apply (B a b)).symm
    rw [e1, e2 (ρ g), e2 (ρ' g), ← Matrix.map_mul, ← Matrix.map_mul, h]
  rcases TheoryLayer.Proofs.Representations.schurZeroOrInvertible N _ J J' ρ ρ' A hirr hirr' hA with h | h
  · exfalso
    apply hM0
    ext i j
    have h1 : (complexEquiv N).symm (M i j) = 0 := congrFun (congrFun h i) j
    exact (map_eq_zero_iff _ (complexEquiv N).symm.injective).1 h1
  · exact ⟨A, h, hA⟩

end TheoryLayer.Proofs.HighestWeight
