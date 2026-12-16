import Mathlib
import TheoryLayer.Books.Manifolds
import TheoryLayer.Proofs.Calculus

/-!
# Proofs for the book `TheoryLayer.Books.Manifolds`

Untrusted proof code. The book assumes the claims of the books `Fields` and `Topology`; the assumptions are provided
from their proofs (the scoped instances `assumeFields` and `assumeTopology1`).

Two sheaves of functions with the same functions are equal (`sheaf_ext`), so a statement "there is exactly one sheaf of
functions such that a function is in it if and only if `P`" holds as soon as the functions with `P` form a sheaf of
functions (`existsUnique_sheaf`). For the induced functions this is elementary. For the smooth functions it follows
from the bridge of `TheoryLayer.Proofs.Calculus`: smoothness restricts to smaller open subsets
(`isSmoothFunction_restrict`) and is a local property (`isSmoothFunction_glue`).
-/

namespace TheoryLayer.Proofs.Manifolds1

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included)
open TheoryLayer.Topology (subsetSpace)
open TheoryLayer.Calculus (vectorSpace IsOpenInVectors IsSmoothFunction IsSmooth)
open TheoryLayer.Manifolds (Functions IsSheafOfFunctions SheafOfFunctions SpaceWithFunctions IsRegular restrict)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.Topology2 (isOpen_subsetSpace)
open scoped TheoryLayer.Proofs.Topology2
open TheoryLayer.Proofs.Calculus
open scoped ContDiff _root_.Topology

/-! ## Uniqueness of a sheaf of functions with given functions -/

section Sheaf

variable {N : NumberSystem} {M : Type} [TheoryLayer.Topology.TopologicalSpace M]

/-- Two sheaves of functions with the same functions are equal. -/
theorem sheaf_ext {𝒪 𝒪' : SheafOfFunctions N M} (h : ∀ U g, 𝒪.functions U g ↔ 𝒪'.functions U g) :
    𝒪 = 𝒪' := by
  obtain ⟨F, hF⟩ := 𝒪
  obtain ⟨F', hF'⟩ := 𝒪'
  have : F = F' := funext fun U => funext fun g => propext (h U g)
  subst this
  rfl

/-- If the functions with the property `P` form a sheaf of functions, there is exactly one sheaf of functions whose
functions are the functions with the property `P`. -/
theorem existsUnique_sheaf (P : Functions N M) (hP : IsSheafOfFunctions N P) :
    TheoryLayer.Logic.ExistsUnique fun 𝒪 : SheafOfFunctions N M => ∀ U g, 𝒪.functions U g ↔ P U g :=
  ⟨⟨P, hP⟩, fun _ _ => Iff.rfl, fun _ h => sheaf_ext h⟩

end Sheaf

/-! ## The induced functions -/

theorem inducedExistsUnique : TheoryLayer.Manifolds.InducedExistsUnique := by
  intro N M _ _ S τS
  have h𝒪 := (SpaceWithFunctions.sheaf (N := N) (M := M)).isSheafOfFunctions
  have hτ := (TheoryLayer.Topology.TopologicalSpace.topology (X := M)).isTopology
  refine existsUnique_sheaf (N := N) _ ?_
  refine ⟨fun V g h => h.1, ?_, ?_⟩
  · intro V V' hV' g hopen hg
    refine ⟨hopen, fun x => ?_⟩
    obtain ⟨U, f, hf, hx, hfg⟩ := hg.2 ⟨x.val, hV' x.val x.mem⟩
    exact ⟨U, f, hf, hx, fun y hy => hfg ⟨y.val, hV' y.val y.mem⟩ hy⟩
  · intro V g hV hloc
    refine ⟨hV, fun x => ?_⟩
    obtain ⟨V', hV', hV'open, hxV', hg⟩ := hloc x
    obtain ⟨U, f, hf, hx, hfg⟩ := hg.2 ⟨x.val, hxV'⟩
    obtain ⟨U0, hU0, rfl⟩ := (isOpen_subsetSpace S V').1 hV'open
    have hUopen := h𝒪.isOpen U f hf
    refine ⟨TheoryLayer.Sets.inter U U0, restrict (fun m hm => hm.1) f,
      h𝒪.restrict U _ _ f (hτ.inter U U0 hUopen hU0) hf, ⟨hx, hxV'⟩, fun y hy => ?_⟩
    exact hfg ⟨y.val, hy.2⟩ hy.1

/-! ## The smooth functions -/

section Smooth

variable (N : NumberSystem) {I : Type}

/-- The restriction of a function, transported to `ℝ`, agrees with the function on the smaller subset. -/
theorem realFun_restrict {U V : Subset (I → N.R)} (h : Included V U) (g : Elem U → N.R) {x : I → ℝ}
    (hx : x ∈ realSet N V) : realFun N V (restrict h g) x = realFun N U g x := by
  rw [realFun_of_mem N V _ hx, realFun_of_mem N U g (h _ hx)]
  rfl

variable [Fintype I]

/-- The restriction of a smooth function to a smaller open subset is smooth. -/
theorem isSmoothFunction_restrict {U V : Subset (I → N.R)} (h : Included V U) (hV : IsOpenInVectors N V)
    (g : Elem U → N.R) (hg : IsSmoothFunction N U g) : IsSmoothFunction N V (restrict h g) := by
  rw [isSmoothFunction_iff] at hg ⊢
  rw [isOpenInVectors_iff] at hV
  have hsub : realSet N V ⊆ realSet N U := fun x hx => h _ hx
  exact ⟨hV, (hg.2.mono hsub).congr fun x hx => realFun_restrict N h g hx⟩

/-- A function on an open subset which is smooth near every point is smooth. -/
theorem isSmoothFunction_glue {U : Subset (I → N.R)} (g : Elem U → N.R) (hU : IsOpenInVectors N U)
    (hloc : ∀ x : Elem U, ∃ (V : Subset (I → N.R)) (h : Included V U),
      IsOpenInVectors N V ∧ V x.val ∧ IsSmoothFunction N V (restrict h g)) : IsSmoothFunction N U g := by
  rw [isSmoothFunction_iff]
  rw [isOpenInVectors_iff] at hU
  refine ⟨hU, contDiffOn_of_locally_contDiffOn fun x' hx' => ?_⟩
  obtain ⟨x, rfl⟩ := exists_elem N hx'
  obtain ⟨V, h, hV, hxV, hg⟩ := hloc x
  rw [isSmoothFunction_iff] at hg
  refine ⟨realSet N V, hg.1, (toReal_mem_realSet N V x.val).2 hxV, ?_⟩
  exact (hg.2.congr fun y hy => (realFun_restrict N h g hy).symm).mono Set.inter_subset_right

end Smooth

theorem smoothExistsUnique : TheoryLayer.Manifolds.SmoothExistsUnique := by
  intro N I _ τ
  have := finite_of_finite I
  let := Fintype.ofFinite I
  refine existsUnique_sheaf (N := N) _ ?_
  exact ⟨fun U g h => h.1, fun U V h g hV hg => isSmoothFunction_restrict N h hV g hg,
    fun U g hU hloc => isSmoothFunction_glue N g hU hloc⟩

/-- The claims of the book `TheoryLayer.Books.Manifolds`. -/
theorem claims : TheoryLayer.Manifolds.Claims1 where
  calculus := TheoryLayer.Proofs.Calculus.claims
  inducedExistsUnique := inducedExistsUnique
  smoothExistsUnique := smoothExistsUnique

end TheoryLayer.Proofs.Manifolds1
