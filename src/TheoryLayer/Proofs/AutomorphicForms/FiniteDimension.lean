import Mathlib
import TheoryLayer.Drafts.AutomorphicForms
import TheoryLayer.Proofs.AutomorphicForms.Frames
import TheoryLayer.Proofs.AutomorphicForms.Subspaces

/-!
# The algebraic automorphic forms of a given level form a finite-dimensional space

Untrusted proof code, a helper of `TheoryLayer.Proofs.AutomorphicForms`.

By the finiteness of the double cosets (the claim `DoubleCosetsFinite` of the book `FiniteAdeles`), there are finitely
many `r_d ∈ G(𝔸_{F,f})` such that every `g` is `γ r_d k` with `γ ∈ G(F)` and `k ∈ K`. For an algebraic automorphic
form `f`, `f(γ r_d k) = ρ(ι(γ)) f(r_d k) = ρ(ι(γ)) f(r_d)` (automorphy, with the archimedean image `ι(γ)` of
`definiteImageExistsUnique`, and the level), so `f` vanishes if it vanishes at every `r_d` (`eq_zero_of_eq_zero_at`).

So the forms are a Mathlib submodule `S` of the functions `G(𝔸_{F,f}) → ℂᵂ` (`algebraicFormsSubspace`), and
`f ↦ (f(r_d))_d` is an injective linear map from `S` to the finite-dimensional space `D → ℂᵂ`. Hence `S` is
finite-dimensional, and a basis of `S` (`Module.finBasis`) is the finite spanning family. The book's complex numbers
are made a Mathlib field by `fieldOfField`.
-/

namespace TheoryLayer.Proofs.AutomorphicForms

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (product apply)
open TheoryLayer.UnitaryGroup (unitary)
open TheoryLayer.NumberFields (CMField)
open TheoryLayer.FiniteAdeles (FiniteAdele IsMatrixOver unitaryGroupOver adelicMatrix adelicUnitaryGroup
  IsOpenCompactSubgroup)
open TheoryLayer.Rings (ringProduct)
open TheoryLayer.AutomorphicForms (InfinitePlace IsArchimedeanFrame IsAlgebraicAutomorphicForm)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.DiscreteSeries.Solutions (apply_zero')

set_option linter.unusedSectionVars false

section FiniteDimension

variable [TheoryLayer.AutomorphicForms.Claims1]

/-- **A form vanishing at the representatives of the double cosets vanishes**: if every `g` is `γ r_d k`, then
`f(g) = ρ(ι(γ)) f(r_d) = 0`. -/
theorem eq_zero_of_eq_zero_at {N : NumberSystem} {E : Subset N.C} [CMField N E] {I : Type}
    [TheoryLayer.Sets.Finite I] {H : I → I → N.C} {hH : IsMatrixOver N E H} {σ : InfinitePlace N E → N.C → N.C}
    {M : InfinitePlace N E → I → I → N.C} (hF : IsArchimedeanFrame H (TheoryLayer.LinearAlgebra.identity I) σ M)
    {K : Subset (I → I → FiniteAdele N E)} (hK : IsOpenCompactSubgroup N E H hH K) {W : Type}
    [TheoryLayer.Sets.Finite W] {ρ : TheoryLayer.FunctionsOnPowers.Power (InfinitePlace N E) (unitary N I) → W → W → N.C}
    {D : Type} {r : D → I → I → FiniteAdele N E} (hr : ∀ d, adelicUnitaryGroup N E H hH (r d))
    (hdc : ∀ g, adelicUnitaryGroup N E H hH g →
      ∃ (d : D) (γ : I → I → N.C) (hγ : unitaryGroupOver N E H γ) (k : I → I → FiniteAdele N E),
        K k ∧ g = ringProduct (adelicMatrix N E γ hγ.1) (ringProduct (r d) k))
    {f : Elem (adelicUnitaryGroup N E H hH) → W → N.C} (hf : IsAlgebraicAutomorphicForm H hH σ M K ρ f)
    (h0 : ∀ d, f ⟨r d, hr d⟩ = fun _ => 0) (g : Elem (adelicUnitaryGroup N E H hH)) : f g = fun _ => 0 := by
  obtain ⟨d, γ, hγ, k, hk, hg⟩ := hdc g.val g.mem
  have hG := TheoryLayer.FiniteAdeles.Claims.adelicGroup N E I H hH
  let rk : Elem (adelicUnitaryGroup N E H hH) := ⟨ringProduct (r d) k, hG.mul_mem _ _ (hr d) (hK.subset k hk)⟩
  have h1 : f rk = f ⟨r d, hr d⟩ := hf.level ⟨r d, hr d⟩ rk k hk rfl
  obtain ⟨x, hx, -⟩ := definiteImageExistsUnique N E I H σ M hF γ hγ
  rw [hf.automorphy γ hγ rk g x hg hx, h1, h0 d]
  exact apply_zero' (ρ x)

/-- **The algebraic automorphic forms of a given level form a finite-dimensional space.** -/
theorem algebraicFormsFiniteDimensional : TheoryLayer.AutomorphicForms.AlgebraicFormsFiniteDimensional := by
  intro N E _ I _ H hH hHerm hinv _ σ M hF K hK W _ ρ _
  obtain ⟨D, hD, r, hr, hdc⟩ :=
    TheoryLayer.FiniteAdeles.Claims.doubleCosetsFinite N E I H hH hHerm hinv K hK
  have hfin : _root_.Finite D := finite_of_finite D
  have hW : _root_.Finite W := finite_of_finite W
  have hsub := algebraicFormsSubspace N E I H hH σ M K W ρ
  let _ : _root_.Field N.C := fieldOfField
  let S : Submodule N.C (Elem (adelicUnitaryGroup N E H hH) → W → N.C) :=
    { carrier := {f | IsAlgebraicAutomorphicForm H hH σ M K ρ f}
      zero_mem' := hsub.1
      add_mem' := fun {f f'} hf hf' => hsub.2.1 f f' _ (fun _ _ => rfl) hf hf'
      smul_mem' := fun c f hf => hsub.2.2 c f _ (fun _ _ => rfl) hf }
  let Φ : S →ₗ[N.C] (D → W → N.C) :=
    { toFun := fun f d => f.val ⟨r d, hr d⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf0
    apply Subtype.ext
    funext g
    exact eq_zero_of_eq_zero_at hF hK hr hdc f.2 (fun d => congrFun hf0 d) g
  have : IsNoetherian N.C (D → W → N.C) := IsNoetherian.iff_fg.2 inferInstance
  have : Module.Finite N.C S := Module.Finite.of_injective Φ hinj
  let b := Module.finBasis N.C S
  refine ⟨Fin (Module.finrank N.C S), finite_of_mathlib _, fun i => (b i).val, fun i => (b i).2,
    fun f hf => ⟨fun i => b.repr ⟨f, hf⟩ i, fun g w => ?_⟩⟩
  have h := congrArg (fun F : S => F.val g w) (b.sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have : TheoryLayer.Sets.Finite (Fin (Module.finrank N.C S)) := finite_of_mathlib _
  rw [sum_eq_sum]
  exact h.symm

end FiniteDimension

end TheoryLayer.Proofs.AutomorphicForms
