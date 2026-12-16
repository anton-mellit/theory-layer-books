import Mathlib
import TheoryLayer.Drafts.AutomorphicForms
import TheoryLayer.Proofs.ArchimedeanDiscreteSeries.Slices

/-!
# The automorphic forms form vector spaces

Untrusted proof code, a helper of `TheoryLayer.Proofs.AutomorphicForms`.

* **Functions of archimedean type form a vector space** (`isArchimedeanType_zero`, `_add`, `_smul`): smoothness on
  the power is linear (`FunctionsOnPowers/Smooth.lean`), and the slices of a sum or a multiple are the sum or the
  multiple of the slices, whose covariance and equations are linear (`ArchimedeanDiscreteSeries/Slices.lean`). These
  are the parts of `isArchimedeanSolution_add`, … without square integrability.
* **Bounds**: `|z + w|² ≤ 2 |z|² + 2 |w|²` and `|c z|² = |c|² |z|²` (`normSq_add_le`, `normSq_mul`).
* **The automorphic forms** (`automorphicFormsSubspace`) and **the algebraic automorphic forms**
  (`algebraicFormsSubspace`) of a given level form vector spaces: the level and automorphy conditions are linear
  (`apply` is linear: `apply_add'`, `apply_smul'`, `apply_zero'`).
-/

noncomputable section

namespace TheoryLayer.Proofs.AutomorphicForms

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.LinearAlgebra (product apply)
open TheoryLayer.HighestWeight (Index Weight Un)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsClosedSet IsSmooth)
open TheoryLayer.FunctionsOnPowers (Power IsSmoothOnPower)
open TheoryLayer.DiscreteSeries (unitaryPQ IsCovariant SatisfiesEquations)
open TheoryLayer.ArchimedeanDiscreteSeries (Fibre IsSlice IsArchimedeanType)
open TheoryLayer.AutomorphicForms (IsAutomorphicForm IsAlgebraicAutomorphicForm)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.FunctionsOnGroups.Linear (isSmooth_add isSmooth_smul isSmooth_zero)
open TheoryLayer.Proofs.DiscreteSeries.Solutions (apply_add' apply_smul' apply_zero')
open TheoryLayer.Proofs.FunctionsOnPowers (isSmoothOnPower_zero isSmoothOnPower_add isSmoothOnPower_smul)
open TheoryLayer.Proofs.ArchimedeanDiscreteSeries (slice isSlice_slice eq_slice slice_add slice_smul slice_zero
  isCovariant_zero isCovariant_add isCovariant_smul satisfiesEquations_zero satisfiesEquations_add
  satisfiesEquations_smul)

set_option linter.unusedSectionVars false

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite_af {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite_af {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

/-! ## Functions of archimedean type -/

section ArchimedeanType

variable [TheoryLayer.DiscreteSeries.Claims1] [TheoryLayer.FunctionsOnPowers.Claims]
  {N : NumberSystem} {p q : N.Z} [TheoryLayer.Sets.Finite (Index N p)] [TheoryLayer.Sets.Finite (Index N q)]
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] {V : Type} [TheoryLayer.Sets.Finite V]
  {JA JB : V → Type} [∀ v, TheoryLayer.Sets.Finite (JA v)] [∀ v, TheoryLayer.Sets.Finite (JB v)]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  (a : V → Weight N p) (b : V → Weight N q) (A : (v : V) → Un N p → JA v → JA v → N.C)
  (B : (v : V) → Un N q → JB v → JB v → N.C)

theorem isArchimedeanType_zero :
    IsArchimedeanType hG hc hR a b A B (fun _ _ => (0 : N.C)) := by
  refine ⟨isSmoothOnPower_zero hG hc, fun v g y s hs => ?_⟩
  rw [eq_slice hs, slice_zero]
  exact ⟨isCovariant_zero (A v) (B v), isSmooth_zero hG hc,
    satisfiesEquations_zero hG hc hR (a v) (b v) (A v) (B v) _⟩

theorem isArchimedeanType_add {f f' : Power V (unitaryPQ N p q) → Fibre JA JB → N.C}
    (h : IsArchimedeanType hG hc hR a b A B f) (h' : IsArchimedeanType hG hc hR a b A B f') :
    IsArchimedeanType hG hc hR a b A B (fun g x => f g x + f' g x) := by
  obtain ⟨hs, hsl⟩ := h
  obtain ⟨hs', hsl'⟩ := h'
  refine ⟨isSmoothOnPower_add hG hc hs hs', fun v g y s hs'' => ?_⟩
  rw [eq_slice hs'', slice_add]
  obtain ⟨hcov, hsm, heq⟩ := hsl v g y _ (isSlice_slice f g v y)
  obtain ⟨hcov', hsm', heq'⟩ := hsl' v g y _ (isSlice_slice f' g v y)
  exact ⟨isCovariant_add (A v) (B v) hcov hcov', isSmooth_add hG hc hsm hsm',
    satisfiesEquations_add hG hc hR (a v) (b v) (A v) (B v) hsm hsm' _ heq heq'⟩

theorem isArchimedeanType_smul (c : N.C) {f : Power V (unitaryPQ N p q) → Fibre JA JB → N.C}
    (h : IsArchimedeanType hG hc hR a b A B f) :
    IsArchimedeanType hG hc hR a b A B (fun g x => c * f g x) := by
  obtain ⟨hs, hsl⟩ := h
  refine ⟨isSmoothOnPower_smul hG hc c hs, fun v g y s hs' => ?_⟩
  rw [eq_slice hs', slice_smul]
  obtain ⟨hcov, hsm, heq⟩ := hsl v g y _ (isSlice_slice f g v y)
  exact ⟨isCovariant_smul (A v) (B v) c hcov, isSmooth_smul hG hc c hsm,
    satisfiesEquations_smul hG hc hR (a v) (b v) (A v) (B v) c hsm _ heq⟩

end ArchimedeanType

/-! ## Bounds -/

section Bounds

variable {N : NumberSystem}

/-- `|z + w|² ≤ 2 |z|² + 2 |w|²`. -/
theorem normSq_add_le (z w : N.C) :
    TheoryLayer.Numbers.Complex.normSq (z + w) ≤
      2 * TheoryLayer.Numbers.Complex.normSq z + 2 * TheoryLayer.Numbers.Complex.normSq w := by
  show (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) ≤
    2 * (z.re * z.re + z.im * z.im) + 2 * (w.re * w.re + w.im * w.im)
  nlinarith [mul_self_nonneg (z.re - w.re), mul_self_nonneg (z.im - w.im)]

/-- `|c z|² = |c|² |z|²`. -/
theorem normSq_mul (c z : N.C) :
    TheoryLayer.Numbers.Complex.normSq (c * z) =
      TheoryLayer.Numbers.Complex.normSq c * TheoryLayer.Numbers.Complex.normSq z := by
  show (c.re * z.re - c.im * z.im) * (c.re * z.re - c.im * z.im) +
      (c.re * z.im + c.im * z.re) * (c.re * z.im + c.im * z.re) =
    (c.re * c.re + c.im * c.im) * (z.re * z.re + z.im * z.im)
  ring

theorem normSq_nonneg (z : N.C) : 0 ≤ TheoryLayer.Numbers.Complex.normSq z := by
  show 0 ≤ z.re * z.re + z.im * z.im
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end Bounds

/-! ## The automorphic forms form a vector space -/

section Forms

variable [TheoryLayer.AutomorphicForms.Claims1]

/-- **The automorphic forms of level `K` and archimedean type `(a, b, A, B)` form a complex vector space.** -/
theorem automorphicFormsSubspace : TheoryLayer.AutomorphicForms.AutomorphicFormsSubspace := by
  intro N E _ p q _ _ _ H hH σ M K hG hc hR a b JA JB _ _ A B
  refine ⟨⟨fun _ _ _ _ _ => rfl, fun _ => isArchimedeanType_zero hG hc hR a b A B,
      fun _ _ _ _ _ _ _ _ _ _ => rfl, ⟨0, fun _ _ _ => (le_def _ _).1 ?_⟩⟩,
    fun f f' f'' hff h h' => ?_, fun c f f' hff h => ?_⟩
  · exact le_of_eq (show (0 : N.R) * 0 + 0 * 0 = 0 by ring)
  · have e : f'' = fun g x i => f g x i + f' g x i := funext fun g => funext fun x => funext fun i => hff g x i
    subst e
    obtain ⟨C, hC⟩ := h.bounded
    obtain ⟨C', hC'⟩ := h'.bounded
    refine ⟨fun g gk k hk hgk => ?_, fun g => isArchimedeanType_add hG hc hR a b A B (h.archimedeanType g)
      (h'.archimedeanType g), fun γ hγ g γg y x yx hγg hy hyx => ?_, ⟨2 * C + 2 * C', fun g x i => ?_⟩⟩
    · show (fun x i => f gk x i + f' gk x i) = fun x i => f g x i + f' g x i
      rw [h.level g gk k hk hgk, h'.level g gk k hk hgk]
    · show (fun i => f γg yx i + f' γg yx i) = fun i => f g x i + f' g x i
      rw [h.automorphy γ hγ g γg y x yx hγg hy hyx, h'.automorphy γ hγ g γg y x yx hγg hy hyx]
    · refine (le_def _ _).2 ((normSq_add_le _ _).trans ?_)
      have h1 := (le_def _ _).1 (hC g x i)
      have h2 := (le_def _ _).1 (hC' g x i)
      linarith
  · have e : f' = fun g x i => c * f g x i := funext fun g => funext fun x => funext fun i => hff g x i
    subst e
    obtain ⟨C, hC⟩ := h.bounded
    refine ⟨fun g gk k hk hgk => ?_, fun g => isArchimedeanType_smul hG hc hR a b A B c (h.archimedeanType g),
      fun γ hγ g γg y x yx hγg hy hyx => ?_, ⟨TheoryLayer.Numbers.Complex.normSq c * C, fun g x i => ?_⟩⟩
    · show (fun x i => c * f gk x i) = fun x i => c * f g x i
      rw [h.level g gk k hk hgk]
    · show (fun i => c * f γg yx i) = fun i => c * f g x i
      rw [h.automorphy γ hγ g γg y x yx hγg hy hyx]
    · refine (le_def _ _).2 ?_
      rw [normSq_mul]
      exact mul_le_mul_of_nonneg_left ((le_def _ _).1 (hC g x i)) (normSq_nonneg c)

/-- **The algebraic automorphic forms of level `K` and weight `ρ` form a complex vector space.** -/
theorem algebraicFormsSubspace : TheoryLayer.AutomorphicForms.AlgebraicFormsSubspace := by
  intro N E _ I _ H hH σ M K W _ ρ
  refine ⟨⟨fun _ _ _ _ _ => rfl, fun γ hγ g γg x _ _ => (apply_zero' (ρ x)).symm⟩,
    fun f f' f'' hff h h' => ?_, fun c f f' hff h => ?_⟩
  · have e : f'' = fun g w => f g w + f' g w := funext fun g => funext fun w => hff g w
    subst e
    refine ⟨fun g gk k hk hgk => ?_, fun γ hγ g γg x hγg hx => ?_⟩
    · show (fun w => f gk w + f' gk w) = fun w => f g w + f' g w
      rw [h.level g gk k hk hgk, h'.level g gk k hk hgk]
    · show (fun w => f γg w + f' γg w) = apply (ρ x) (fun w => f g w + f' g w)
      rw [apply_add', h.automorphy γ hγ g γg x hγg hx, h'.automorphy γ hγ g γg x hγg hx]
  · have e : f' = fun g w => c * f g w := funext fun g => funext fun w => hff g w
    subst e
    refine ⟨fun g gk k hk hgk => ?_, fun γ hγ g γg x hγg hx => ?_⟩
    · show (fun w => c * f gk w) = fun w => c * f g w
      rw [h.level g gk k hk hgk]
    · show (fun w => c * f γg w) = apply (ρ x) (fun w => c * f g w)
      rw [apply_smul', h.automorphy γ hγ g γg x hγg hx]

end Forms

end TheoryLayer.Proofs.AutomorphicForms
