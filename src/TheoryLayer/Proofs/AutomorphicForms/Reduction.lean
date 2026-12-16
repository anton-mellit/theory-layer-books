import Mathlib
import TheoryLayer.Drafts.AutomorphicForms
import TheoryLayer.Proofs.AutomorphicForms.Frames
import TheoryLayer.Proofs.AutomorphicForms.Subspaces

/-!
# The reduction of finite dimension to arithmetic subgroups

Untrusted proof code, a helper of `TheoryLayer.Proofs.AutomorphicForms`: the claim `FiniteDimensionReduction`.

By the finiteness of the double cosets (`DoubleCosetsFinite` of the book `FiniteAdeles`) there are finitely many
`r_d ∈ G(𝔸_{F,f})` with every `g = γ r_d k`, `γ ∈ G(F)`, `k ∈ K`. For an automorphic form `f`:

* **`f` is determined by the functions `f(r_d)`** (`eq_zero_of_eq_zero_at_reps`): for `g = γ r_d k` and a point `z` of
  `U(p,q)^V`, write `z = ι(γ) x` with `x = ι(γ)⁻¹ z` (`U(p,q)` is a group); then automorphy and level give
  `f(g)(z) = f(r_d k)(x) = f(r_d)(x)`. So `f` vanishes if every `f(r_d)` does.
* **Each `f(r_d)` is invariant under `Γ(r_d, K)`** (`isInvariantBoundedFunction_of_form`): for `y = ι(γ)` with
  `γ r_d = r_d k`, automorphy and level give `f(r_d)(y x) = f(r_d k)(y x) = f(r_d)(x)`; it is of archimedean type and
  bounded since `f` is.

So `f ↦ (f(r_d))_d` is an injective linear map from the forms (a Mathlib submodule, by `automorphicFormsSubspace`)
into the product over `d` of the spans of the finite families given by the hypothesis, which is finite-dimensional.
The forms are then finite-dimensional, and a basis of them is the finite spanning family.
-/

namespace TheoryLayer.Proofs.AutomorphicForms

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.HighestWeight (Index Weight Un)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsClosedSet)
open TheoryLayer.FunctionsOnPowers (Power)
open TheoryLayer.NumberFields (CMField)
open TheoryLayer.DiscreteSeries (signMatrix unitaryPQ)
open TheoryLayer.ArchimedeanDiscreteSeries (Fibre)
open TheoryLayer.FiniteAdeles (FiniteAdele IsMatrixOver unitaryGroupOver adelicMatrix adelicUnitaryGroup
  IsOpenCompactSubgroup)
open TheoryLayer.Rings (ringProduct)
open TheoryLayer.AutomorphicForms (InfinitePlace IsArchimedeanFrame IsArchimedeanImage IsAutomorphicForm
  arithmeticSubgroup IsInvariantBoundedFunction)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra

set_option linter.unusedSectionVars false

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite_red {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  @Fintype.ofFinite I (finite_of_finite I)

section Reduction

variable [TheoryLayer.AutomorphicForms.Claims1] {N : NumberSystem} {E : Subset N.C} [CMField N E] {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)]
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] {JA JB : InfinitePlace N E → Type}
  [∀ τ, TheoryLayer.Sets.Finite (JA τ)] [∀ τ, TheoryLayer.Sets.Finite (JB τ)]
  {H : Index N (Arithmetic.add p q) → Index N (Arithmetic.add p q) → N.C} {hH : IsMatrixOver N E H}
  {σ : InfinitePlace N E → N.C → N.C}
  {M : InfinitePlace N E → Index N (Arithmetic.add p q) → Index N (Arithmetic.add p q) → N.C}
  {K : Subset (Index N (Arithmetic.add p q) → Index N (Arithmetic.add p q) → FiniteAdele N E)}
  {hG : IsMatrixGroup (unitaryPQ N p q)} {hc : IsClosedSet (unitaryPQ N p q)} {hR : IsRealForm (unitaryPQ N p q)}
  {a : InfinitePlace N E → Weight N p} {b : InfinitePlace N E → Weight N q}
  {A : (τ : InfinitePlace N E) → Un N p → JA τ → JA τ → N.C} {B : (τ : InfinitePlace N E) → Un N q → JB τ → JB τ → N.C}

/-- **Every point of `U(p,q)^V` is `y x`**: for `y` and `z` in `U(p,q)^V` there is `x` with `z = y x` at each
place (`x = y⁻¹ z`). -/
theorem exists_mul_eq (hG : IsMatrixGroup (unitaryPQ N p q)) (y z : Power (InfinitePlace N E) (unitaryPQ N p q)) :
    ∃ x : Power (InfinitePlace N E) (unitaryPQ N p q), ∀ τ, (z τ).val = product (y τ).val (x τ).val := by
  have hinv : ∀ τ, ∃ h, unitaryPQ N p q h ∧ product (y τ).val h = identity _ ∧ product h (y τ).val = identity _ :=
    fun τ => hG.inv_mem (y τ).val (y τ).mem
  choose yi hyi using hinv
  refine ⟨fun τ => ⟨product (yi τ) (z τ).val, hG.mul_mem _ _ (hyi τ).1 (z τ).mem⟩, fun τ => ?_⟩
  show (z τ).val = product (y τ).val (product (yi τ) (z τ).val)
  rw [← productAssociative N.C _ _ _ _ (y τ).val (yi τ) (z τ).val, (hyi τ).2.1,
    (identityNeutral N.C _ _ (z τ).val).1]

/-- **An automorphic form vanishing at the representatives of the double cosets vanishes.** -/
theorem eq_zero_of_eq_zero_at_reps (hF : IsArchimedeanFrame H (signMatrix N p q) σ M)
    (hK : IsOpenCompactSubgroup N E H hH K) {D : Type}
    {r : D → Index N (Arithmetic.add p q) → Index N (Arithmetic.add p q) → FiniteAdele N E}
    (hr : ∀ d, adelicUnitaryGroup N E H hH (r d))
    (hdc : ∀ g, adelicUnitaryGroup N E H hH g →
      ∃ (d : D) (γ : Index N (Arithmetic.add p q) → Index N (Arithmetic.add p q) → N.C)
        (hγ : unitaryGroupOver N E H γ) (k : Index N (Arithmetic.add p q) → Index N (Arithmetic.add p q) →
          FiniteAdele N E),
        K k ∧ g = ringProduct (adelicMatrix N E γ hγ.1) (ringProduct (r d) k))
    {f : Elem (adelicUnitaryGroup N E H hH) → Power (InfinitePlace N E) (unitaryPQ N p q) → Fibre JA JB → N.C}
    (hf : IsAutomorphicForm H hH σ M K hG hc hR a b A B f) (h0 : ∀ d, f ⟨r d, hr d⟩ = fun _ _ => 0)
    (g : Elem (adelicUnitaryGroup N E H hH)) : f g = fun _ _ => 0 := by
  obtain ⟨d, γ, hγ, k, hk, hg⟩ := hdc g.val g.mem
  have hAG := TheoryLayer.FiniteAdeles.Claims.adelicGroup N E (Index N (Arithmetic.add p q)) H hH
  let rk : Elem (adelicUnitaryGroup N E H hH) := ⟨ringProduct (r d) k, hAG.mul_mem _ _ (hr d) (hK.subset k hk)⟩
  have h1 : f rk = f ⟨r d, hr d⟩ := hf.level ⟨r d, hr d⟩ rk k hk rfl
  obtain ⟨y, hy, -⟩ := archimedeanImageExistsUnique N E p q H σ M hF γ hγ
  funext z
  obtain ⟨x, hx⟩ := exists_mul_eq hG y z
  rw [hf.automorphy γ hγ rk g y x z hg hy hx, h1, h0 d]

/-- **The value of an automorphic form at `g₀` is a bounded function of archimedean type invariant under
`Γ(g₀, K)`.** -/
theorem isInvariantBoundedFunction_of_form (hK : IsOpenCompactSubgroup N E H hH K)
    {f : Elem (adelicUnitaryGroup N E H hH) → Power (InfinitePlace N E) (unitaryPQ N p q) → Fibre JA JB → N.C}
    (hf : IsAutomorphicForm H hH σ M K hG hc hR a b A B f) (g₀ : Elem (adelicUnitaryGroup N E H hH)) :
    IsInvariantBoundedFunction (arithmeticSubgroup H hH σ M K g₀) hG hc hR a b A B (f g₀) := by
  refine ⟨hf.archimedeanType g₀, fun y x yx hy hyx => ?_, ?_⟩
  · obtain ⟨γ, hγ, k, hk, hγk, hyγ⟩ := hy
    have hAG := TheoryLayer.FiniteAdeles.Claims.adelicGroup N E (Index N (Arithmetic.add p q)) H hH
    let gk : Elem (adelicUnitaryGroup N E H hH) := ⟨ringProduct g₀.val k, hAG.mul_mem _ _ g₀.mem (hK.subset k hk)⟩
    have h1 : f gk = f g₀ := hf.level g₀ gk k hk rfl
    exact (congrFun h1 yx).symm.trans (hf.automorphy γ hγ g₀ gk y x yx hγk.symm hyγ hyx)
  · obtain ⟨C, hC⟩ := hf.bounded
    exact ⟨C, fun x i => hC g₀ x i⟩

end Reduction

/-- **The reduction to arithmetic subgroups**: finite dimension of the bounded functions of archimedean type invariant
under the arithmetic subgroups `Γ(g₀, K)` gives finite dimension of the automorphic forms, for every gap. -/
theorem finiteDimensionReduction [TheoryLayer.AutomorphicForms.Claims1] :
    TheoryLayer.AutomorphicForms.FiniteDimensionReduction := by
  intro gap hInv N E _ p q _ _ _ hp hq H hH hHerm hinv hsig σ M hF K hK a b hab hgap JA JB _ _ A B hA hB hAi hBi
    hG hc hR
  obtain ⟨D, hD, r, hr, hdc⟩ :=
    TheoryLayer.FiniteAdeles.Claims.doubleCosetsFinite N E (Index N (Arithmetic.add p q)) H hH hHerm hinv K hK
  have hspan := fun d => hInv N E p q hp hq H hH hHerm hinv hsig σ M hF K hK a b hab hgap JA JB A B hA hB hAi hBi
    hG hc hR ⟨r d, hr d⟩
  choose Dd hDd e _ hsp using hspan
  have hfinD : _root_.Finite D := finite_of_finite D
  have hfinDd : ∀ d, _root_.Finite (Dd d) := fun d => finite_of_finite (Dd d)
  have hsub := automorphicFormsSubspace N E p q H hH σ M K hG hc hR a b JA JB A B
  let _ : _root_.Field N.C := fieldOfField
  let S : Submodule N.C
      (Elem (adelicUnitaryGroup N E H hH) → Power (InfinitePlace N E) (unitaryPQ N p q) → Fibre JA JB → N.C) :=
    { carrier := {f | IsAutomorphicForm H hH σ M K hG hc hR a b A B f}
      zero_mem' := hsub.1
      add_mem' := fun {f f'} hf hf' => hsub.2.1 f f' _ (fun _ _ _ => rfl) hf hf'
      smul_mem' := fun c f hf => hsub.2.2 c f _ (fun _ _ _ => rfl) hf }
  let T : D → Submodule N.C (Power (InfinitePlace N E) (unitaryPQ N p q) → Fibre JA JB → N.C) :=
    fun d => Submodule.span N.C (Set.range (e d))
  have hT : ∀ d, Module.Finite N.C (T d) := fun d => Module.Finite.span_of_finite N.C (Set.finite_range (e d))
  have hmem : ∀ (f : S) (d : D), f.val ⟨r d, hr d⟩ ∈ T d := by
    intro f d
    obtain ⟨c, hcf⟩ := hsp d _ (isInvariantBoundedFunction_of_form hK f.2 ⟨r d, hr d⟩)
    have : f.val ⟨r d, hr d⟩ = ∑ j, c j • e d j := by
      funext x i
      rw [hcf x i, Finset.sum_apply, Finset.sum_apply, sum_eq_sum]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let Φ : S →ₗ[N.C] ((d : D) → T d) :=
    { toFun := fun f d => ⟨f.val ⟨r d, hr d⟩, hmem f d⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf0
    apply Subtype.ext
    funext g
    exact eq_zero_of_eq_zero_at_reps hF hK hr hdc f.2
      (fun d => congrArg Subtype.val (congrFun hf0 d)) g
  have : IsNoetherian N.C ((d : D) → T d) := IsNoetherian.iff_fg.2 inferInstance
  have : Module.Finite N.C S := Module.Finite.of_injective Φ hinj
  let bS := Module.finBasis N.C S
  refine ⟨Fin (Module.finrank N.C S), finite_of_mathlib _, fun i => (bS i).val, fun i => (bS i).2,
    fun f hf => ⟨fun i => bS.repr ⟨f, hf⟩ i, fun g x i => ?_⟩⟩
  have h := congrArg (fun F : S => F.val g x i) (bS.sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have : TheoryLayer.Sets.Finite (Fin (Module.finrank N.C S)) := finite_of_mathlib _
  rw [sum_eq_sum]
  exact h.symm

end TheoryLayer.Proofs.AutomorphicForms
