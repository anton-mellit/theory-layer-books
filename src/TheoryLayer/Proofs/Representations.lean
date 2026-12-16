import Mathlib
import TheoryLayer.Books.Representations
import TheoryLayer.Proofs.UnitaryGroup2

/-!
# Proofs for the book `TheoryLayer.Books.Representations`

Untrusted proof code. The book assumes the claims of the book `UnitaryGroup`; the assumption is provided from their
proofs (a scoped instance). The book's subspaces of `K^J` are Mathlib's `Submodule`s of `J → K` (`toSubmodule`,
`isSubspace_submodule`), so that irreducibility is a statement about submodules invariant under `Matrix.mulVec`
(`isIrreducible_iff`), and intertwiners are matrices commuting in Mathlib's sense (`isIntertwiner_iff`). The first
claim follows from `Matrix.trace_mul_comm`; Schur's lemma from the kernel, the range and (over the algebraically closed
field `N.C`, `isAlgClosed`) an eigenspace of the linear map of the intertwiner.
-/

noncomputable section

namespace TheoryLayer.Proofs.Representations

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset)
open TheoryLayer.LinearAlgebra (identity product apply trace IsInverse IsInvertible IsSubspace IsInvariant)
open TheoryLayer.Representations (IsInvariantSubspace IsIrreducible IsIntertwiner AreIsomorphic character)
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom complexHom_injective complexHom_surjective)

/-- The claims of `UnitaryGroup` hold. -/
scoped instance assumeUnitaryGroup : TheoryLayer.UnitaryGroup.Claims :=
  TheoryLayer.Proofs.UnitaryGroup2.claims

/-! ## Subspaces and submodules -/

section Subspaces

variable {K : Type} [TheoryLayer.Fields.Field K] {J : Type}

/-- **A subspace in the sense of the book as a `Submodule` of Mathlib**, with the same vectors. -/
def toSubmodule (W : Subset (J → K)) (h : IsSubspace W) : Submodule K (J → K) where
  carrier := {v | W v}
  add_mem' := fun {v w} hv hw => h.2.1 v w hv hw
  zero_mem' := h.1
  smul_mem' := fun a v hv => h.2.2 a v hv

theorem mem_toSubmodule (W : Subset (J → K)) (h : IsSubspace W) (v : J → K) : v ∈ toSubmodule W h ↔ W v :=
  Iff.rfl

/-- The vectors of a `Submodule` of Mathlib form a subspace in the sense of the book. -/
theorem isSubspace_submodule (S : Submodule K (J → K)) : IsSubspace (fun v : J → K => v ∈ S) :=
  ⟨S.zero_mem, fun _ _ hv hw => S.add_mem hv hw, fun a _ hv => S.smul_mem a hv⟩

/-- The book's subspaces are exactly the sets of vectors of Mathlib's submodules. -/
theorem isSubspace_iff (W : Subset (J → K)) : IsSubspace W ↔ ∃ S : Submodule K (J → K), W = fun v => v ∈ S :=
  ⟨fun h => ⟨toSubmodule W h, rfl⟩, fun ⟨S, hS⟩ => hS ▸ isSubspace_submodule S⟩

/-- The book's invariance of a set of vectors under a matrix, in terms of `Matrix.mulVec`. -/
theorem isInvariant_iff [TheoryLayer.Sets.Finite J] [Fintype J] (A : J → J → K) (W : Subset (J → K)) :
    IsInvariant A W ↔ ∀ v, W v → W (Matrix.mulVec (Matrix.of A) v) := by
  unfold TheoryLayer.LinearAlgebra.IsInvariant
  refine forall_congr' fun v => ?_
  rw [apply_eq]

end Subspaces

/-! ## Representations in terms of Mathlib -/

section Bridge

variable (N : NumberSystem) {G J J' : Type}

/-- The book's zero vector is Mathlib's `0`. -/
theorem zero_eq : (TheoryLayer.Representations.zero N : J → N.C) = 0 := rfl

/-- **The book's invariant subspaces are Mathlib's submodules invariant under `Matrix.mulVec`.** -/
theorem isInvariantSubspace_iff [TheoryLayer.Sets.Finite J] [Fintype J] (ρ : G → J → J → N.C)
    (W : Subset (J → N.C)) :
    IsInvariantSubspace N ρ W ↔ ∃ S : Submodule N.C (J → N.C),
      (W = fun v => v ∈ S) ∧ ∀ g, ∀ v ∈ S, Matrix.mulVec (Matrix.of (ρ g)) v ∈ S := by
  constructor
  · rintro ⟨hs, hi⟩
    exact ⟨toSubmodule W hs, rfl, fun g v hv => (isInvariant_iff (ρ g) W).1 (hi g) v hv⟩
  · rintro ⟨S, rfl, hS⟩
    exact ⟨isSubspace_submodule S, fun g => (isInvariant_iff (ρ g) _).2 (hS g)⟩

/-- **The book's irreducibility in terms of Mathlib**: `J → N.C` is nontrivial, and every submodule invariant under
all `ρ g` is `⊥` or `⊤`. -/
theorem isIrreducible_iff [TheoryLayer.Sets.Finite J] [Fintype J] (ρ : G → J → J → N.C) :
    IsIrreducible N ρ ↔ Nontrivial (J → N.C) ∧ ∀ S : Submodule N.C (J → N.C),
      (∀ g, ∀ v ∈ S, Matrix.mulVec (Matrix.of (ρ g)) v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  constructor
  · rintro ⟨⟨v, hv⟩, h⟩
    refine ⟨⟨v, 0, hv⟩, fun S hS => ?_⟩
    rcases h (fun v => v ∈ S) ((isInvariantSubspace_iff N ρ _).2 ⟨S, rfl, hS⟩) with h1 | h1
    · exact Or.inl ((Submodule.eq_bot_iff _).2 fun v hv => h1 v hv)
    · exact Or.inr (Submodule.eq_top_iff'.2 h1)
  · rintro ⟨hn, h⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : J → N.C)
    refine ⟨⟨v, hv⟩, fun W hW => ?_⟩
    obtain ⟨S, rfl, hS⟩ := (isInvariantSubspace_iff N ρ W).1 hW
    rcases h S hS with h1 | h1
    · exact Or.inl fun v hv => (Submodule.eq_bot_iff _).1 h1 v hv
    · exact Or.inr fun v => h1 ▸ Submodule.mem_top

/-- **The book's intertwiners in terms of Mathlib's product of matrices.** -/
theorem isIntertwiner_iff [TheoryLayer.Sets.Finite J] [Fintype J] [TheoryLayer.Sets.Finite J'] [Fintype J']
    (ρ : G → J → J → N.C) (ρ' : G → J' → J' → N.C) (A : J' → J → N.C) :
    IsIntertwiner N ρ ρ' A ↔ ∀ g, Matrix.of A * Matrix.of (ρ g) = Matrix.of (ρ' g) * Matrix.of A := by
  unfold TheoryLayer.Representations.IsIntertwiner
  refine forall_congr' fun g => ?_
  rw [product_eq, product_eq]
  exact Iff.rfl

/-- The book's character is Mathlib's trace. -/
theorem character_apply [TheoryLayer.Sets.Finite J] [Fintype J] (ρ : G → J → J → N.C) (g : G) :
    character N ρ g = Matrix.trace (Matrix.of (ρ g)) :=
  trace_eq _

/-- The book's complex numbers are isomorphic, as a ring, to Mathlib's. -/
noncomputable def complexEquiv : N.C ≃+* ℂ :=
  RingEquiv.ofBijective (complexHom N) ⟨complexHom_injective N, complexHom_surjective N⟩

/-- **The book's complex numbers are algebraically closed** (as the field `fieldOfField`). -/
theorem isAlgClosed : @IsAlgClosed N.C fieldOfField :=
  letI : _root_.Field N.C := fieldOfField
  IsAlgClosed.of_ringEquiv ℂ N.C (complexEquiv N).symm

end Bridge

/-! ## The claims -/

theorem isomorphicSameCharacter : TheoryLayer.Representations.IsomorphicSameCharacter := by
  classical
  intro N G J J' _ _ ρ ρ' ⟨A, ⟨B, hB⟩, hA⟩
  have := finite_of_finite J
  have := finite_of_finite J'
  let := Fintype.ofFinite J
  let := Fintype.ofFinite J'
  funext g
  rw [character_apply, character_apply]
  obtain ⟨h1, h2⟩ := (isInverse_iff A B).1 hB
  have hg := (isIntertwiner_iff N ρ ρ' A).1 hA g
  calc Matrix.trace (Matrix.of (ρ g))
      = Matrix.trace (Matrix.of B * Matrix.of A * Matrix.of (ρ g)) := by rw [h2, Matrix.one_mul]
    _ = Matrix.trace (Matrix.of B * (Matrix.of (ρ' g) * Matrix.of A)) := by rw [Matrix.mul_assoc, hg]
    _ = Matrix.trace (Matrix.of (ρ' g) * Matrix.of A * Matrix.of B) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Matrix.of (ρ' g)) := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

theorem schurZeroOrInvertible : TheoryLayer.Representations.SchurZeroOrInvertible := by
  classical
  intro N G J J' _ _ ρ ρ' A hρ hρ' hA
  have := finite_of_finite J
  have := finite_of_finite J'
  let := Fintype.ofFinite J
  let := Fintype.ofFinite J'
  obtain ⟨hn, hirr⟩ := (isIrreducible_iff N ρ).1 hρ
  obtain ⟨hn', hirr'⟩ := (isIrreducible_iff N ρ').1 hρ'
  have hA' := (isIntertwiner_iff N ρ ρ' A).1 hA
  let f : (J → N.C) →ₗ[N.C] (J' → N.C) := Matrix.toLin' (Matrix.of A)
  have hk := hirr (LinearMap.ker f) (fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    have hv' : (Matrix.of A).mulVec v = 0 := hv
    show (Matrix.of A).mulVec ((Matrix.of (ρ g)).mulVec v) = 0
    rw [Matrix.mulVec_mulVec, hA' g, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero])
  have hr := hirr' (LinearMap.range f) (fun g v ⟨w, hw⟩ => ⟨(Matrix.of (ρ g)).mulVec w, by
    show (Matrix.of A).mulVec ((Matrix.of (ρ g)).mulVec w) = _
    rw [Matrix.mulVec_mulVec, hA' g, ← Matrix.mulVec_mulVec, ← hw]; rfl⟩)
  rcases hk with hk | hk
  · right
    rcases hr with hr | hr
    · exfalso
      have hf : f = 0 := LinearMap.range_eq_bot.1 hr
      have : LinearMap.ker f = ⊤ := LinearMap.ker_eq_top.2 hf
      exact bot_ne_top (hk.symm.trans this)
    · let e : (J → N.C) ≃ₗ[N.C] (J' → N.C) :=
        LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.1 hk, LinearMap.range_eq_top.1 hr⟩
      let B : _root_.Matrix J J' N.C := LinearMap.toMatrix' e.symm.toLinearMap
      refine ⟨B, (isInverse_iff A B).2 ⟨?_, ?_⟩⟩
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        show f ∘ₗ Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) = _
        rw [Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v => ?_
        exact e.apply_symm_apply v
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        show Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) ∘ₗ f = _
        rw [Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v => ?_
        exact e.symm_apply_apply v
  · left
    have hf : f = 0 := LinearMap.ker_eq_top.1 hk
    have h0 : Matrix.of A = 0 := Matrix.toLin'.injective (by rw [map_zero]; exact hf)
    funext i j
    exact congrFun (congrFun h0 i) j

theorem schurScalar : TheoryLayer.Representations.SchurScalar := by
  classical
  intro N G J _ ρ A hρ hA
  have := finite_of_finite J
  let := Fintype.ofFinite J
  obtain ⟨hn, hirr⟩ := (isIrreducible_iff N ρ).1 hρ
  have hA' := (isIntertwiner_iff N ρ ρ A).1 hA
  let : _root_.Field N.C := fieldOfField
  have : IsAlgClosed N.C := isAlgClosed N
  let f : Module.End N.C (J → N.C) := Matrix.toLin' (Matrix.of A)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  have he := hirr (Module.End.eigenspace f c) (fun g v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hv' : (Matrix.of A).mulVec v = c • v := hv
    show (Matrix.of A).mulVec ((Matrix.of (ρ g)).mulVec v) = c • _
    rw [Matrix.mulVec_mulVec, hA' g, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul])
  rcases he with he | he
  · exact absurd he (Module.End.hasEigenvalue_iff.1 hc)
  · refine ⟨c, ?_⟩
    funext i j
    have hm : (Pi.single j 1 : J → N.C) ∈ Module.End.eigenspace f c := he ▸ Submodule.mem_top
    have h1 : (Matrix.of A).mulVec (Pi.single j 1) = c • (Pi.single j 1 : J → N.C) :=
      Module.End.mem_eigenspace_iff.1 hm
    have h2 := congrFun h1 i
    rw [Matrix.mulVec_single_one] at h2
    rw [identity_eq]
    show A i j = c * (if i = j then 1 else 0)
    by_cases hij : i = j <;> simpa [Pi.single_apply, hij] using h2

/-- The claims of the book `TheoryLayer.Books.Representations`, under its assumption (the claims of the book
`UnitaryGroup`). -/
theorem claims : TheoryLayer.Representations.Claims where
  unitaryGroup := assumeUnitaryGroup
  isomorphicSameCharacter := isomorphicSameCharacter
  schurZeroOrInvertible := schurZeroOrInvertible
  schurScalar := schurScalar

end TheoryLayer.Proofs.Representations
