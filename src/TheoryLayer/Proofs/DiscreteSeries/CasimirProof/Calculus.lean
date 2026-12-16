import Mathlib
import TheoryLayer.Proofs.FunctionsOnGroups.Bracket

/-!
# Complexified right derivatives: a chosen derivative, constant matrices, commutators

Untrusted proof code. Let `G` be a closed group of matrices which is a real form, in the sense of the book
`TheoryLayer.Books.FunctionsOnGroups`, and let `F` be a function on `G` with values in the vectors `J → N.C` of the
book. Write `F̂ g x` for the value `F g x` as a complex number of Mathlib (`hat F`).

* **`rd hG Z F`**, the complexified right derivative `R_Z F`: a function `D` with
  `IsComplexRightDerivative hG F Z D` if there is one, and `0` otherwise. For a smooth `F` it is a complexified right
  derivative (`rd_spec`) and smooth (`isSmooth_rd`); a complexified right derivative is unique
  (`isComplexRightDerivative_unique`), so `rd hG Z F` is any given one (`rd_eq`) and it is the book's
  `complexRightDerivative` (`crd_eq_rd`).
* **Constant matrices commute with derivatives** (`rightDerivative_linear`, `complexRightDerivative_linear`,
  `rd_linear`): if `Σ_k T_k F̂_k(g) = 0` for all `g`, for finitely many functions `F_k` and constant complex matrices
  `T_k`, then `Σ_k T_k (R_Z F_k)^(g) = 0` for all `g`. Indeed for a real direction `X` every coordinate of
  `x ↦ Σ_k T_k F̂_k(g exp(x X))` is the zero function, and its derivative at `0` is the corresponding coordinate of
  `Σ_k T_k (R_X F_k)^(g)`; a complex direction is `A + i B`, with the same `A`, `B` for all `k`. Special case
  (`rd_const`): if `Φ̂(g) = T F̂(g)` for all `g` then `(R_Z Φ)^(g) = T (R_Z F)^(g)`.
* **The commutator** (`rd_bracket`): `(R_Z R_W F)^ − (R_W R_Z F)^ = (R_{[Z, W]} F)^` for a smooth `F`
  (`complexRightDerivative_bracket` of `Bracket.lean`).
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LieAlgebra (lieAlgebra imag add smul bracket)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup rightMove IsRightDerivative IsSmooth IsComplexRightDerivative
  IsRealForm complexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom)
open TheoryLayer.Proofs.LieAlgebra (complexHom_imag)
open TheoryLayer.Proofs.FunctionsOnGroups
open TheoryLayer.Proofs.FunctionsOnGroups.Bracket (exists_isComplexRightDerivative
  isSmooth_of_isComplexRightDerivative complexRightDerivative_bracket)
open Matrix

set_option linter.unusedSectionVars false

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {J J' K : Type} {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G)

/-- **`F̂`**: a function with values in the book's vectors, as a function with values in Mathlib's complex
vectors. -/
def hat (F : Elem G → J → N.C) : Elem G → J → ℂ := fun g x => complexHom N (F g x)

theorem hat_apply (F : Elem G → J → N.C) (g : Elem G) (x : J) : hat F g x = complexHom N (F g x) := rfl

/-! ## Constant matrices commute with derivatives -/

/-- **Constant matrices commute with right derivatives**: if `Σ_k T_k F̂_k = 0` on `G` then `Σ_k T_k (R_X F_k)^ = 0`
on `G`. -/
theorem rightDerivative_linear [Fintype K] [Fintype J] {F D : K → Elem G → J → N.C} {X : I → I → N.C}
    {hX : lieAlgebra G X} (hD : ∀ k, IsRightDerivative hG (F k) X hX (D k)) (T : K → Matrix J' J ℂ)
    (h : ∀ g, ∑ k, T k *ᵥ hat (F k) g = 0) (g : Elem G) : ∑ k, T k *ᵥ hat (D k) g = 0 := by
  funext a
  have h1 : HasDerivAt
      (fun x : ℝ => ∑ k, ∑ y, T k a y * complexHom N (F k (rightMove hG g X hX ((realEquiv N.R).symm x)) y))
      (∑ k, ∑ y, T k a y * complexHom N (D k g y)) 0 :=
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun y _ =>
      (IsRightDerivative.hasDerivAt hG (hD k) g y).const_mul _
  have h2 : (fun x : ℝ => ∑ k, ∑ y, T k a y *
      complexHom N (F k (rightMove hG g X hX ((realEquiv N.R).symm x)) y)) = fun _ => 0 := by
    funext x
    have h3 := congrFun (h (rightMove hG g X hX ((realEquiv N.R).symm x))) a
    simpa only [Finset.sum_apply, mulVec, dotProduct, hat, Pi.zero_apply] using h3
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  simpa only [Finset.sum_apply, mulVec, dotProduct, hat, Pi.zero_apply] using h3

variable (hc : IsClosedMatrix G) (hR : IsRealForm G)

include hc hR in
/-- **A complexified right derivative is unique.** -/
theorem isComplexRightDerivative_unique {F D D' : Elem G → J → N.C} {Z : I → I → N.C}
    (h : IsComplexRightDerivative hG F Z D) (h' : IsComplexRightDerivative hG F Z D') : D = D' := by
  obtain ⟨A, hA, B, hB, FA, FB, hZ, hFA, hFB, rfl⟩ := h
  obtain ⟨A', hA', B', hB', FA', FB', hZ', hFA', hFB', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := decompose_unique hR (fun _ _ hX hY => lieAlgebra_add_mem_of_isClosed hG hc hX hY) hA' hB'
    hA hB (hZ'.symm.trans hZ)
  rw [IsRightDerivative.unique hG hFA' hFA, IsRightDerivative.unique hG hFB' hFB]

include hc hR in
/-- **Constant matrices commute with complexified right derivatives**: if `Σ_k T_k F̂_k = 0` on `G` then
`Σ_k T_k (R_Z F_k)^ = 0` on `G`. -/
theorem complexRightDerivative_linear [Fintype K] [Fintype J] {F D : K → Elem G → J → N.C} {Z : I → I → N.C}
    (hD : ∀ k, IsComplexRightDerivative hG (F k) Z (D k)) (T : K → Matrix J' J ℂ)
    (h : ∀ g, ∑ k, T k *ᵥ hat (F k) g = 0) (g : Elem G) : ∑ k, T k *ᵥ hat (D k) g = 0 := by
  obtain ⟨A, B, hA, hB, hZ⟩ := hR.1 Z
  have key : ∀ k, ∃ FA FB : Elem G → J → N.C, IsRightDerivative hG (F k) A hA FA ∧
      IsRightDerivative hG (F k) B hB FB ∧ D k = fun g a => FA g a + imag N * FB g a := by
    intro k
    obtain ⟨A', hA', B', hB', FA, FB, hZ', hFA, hFB, hDk⟩ := hD k
    obtain ⟨rfl, rfl⟩ := decompose_unique hR (fun _ _ hX hY => lieAlgebra_add_mem_of_isClosed hG hc hX hY) hA'
      hB' hA hB (hZ'.symm.trans hZ)
    exact ⟨FA, FB, hFA, hFB, hDk⟩
  choose FA FB hFA hFB hDk using key
  have e1 := rightDerivative_linear hG hFA T h g
  have e2 := rightDerivative_linear hG hFB T h g
  have e3 : ∀ k, hat (D k) g = hat (FA k) g + Complex.I • hat (FB k) g := by
    intro k
    funext a
    rw [hDk k]
    simp only [hat, map_add, map_mul, complexHom_imag, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [e3, Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum, e1, e2,
    smul_zero, add_zero]

/-! ## The chosen derivative -/

open Classical in
/-- **The complexified right derivative `R_Z F`**: a function `D` with `IsComplexRightDerivative hG F Z D` if there is
one, and `0` otherwise. -/
def rd (Z : I → I → N.C) (F : Elem G → J → N.C) : Elem G → J → N.C :=
  if h : ∃ D, IsComplexRightDerivative hG F Z D then h.choose else fun _ _ => 0

include hR in
/-- For a smooth `F`, `rd hG Z F` is a complexified right derivative of `F` at `Z`. -/
theorem rd_spec {F : Elem G → J → N.C} (hF : IsSmooth hG F) (Z : I → I → N.C) :
    IsComplexRightDerivative hG F Z (rd hG Z F) := by
  have h := exists_isComplexRightDerivative hG hR hF Z
  rw [rd, dite_eq_left h]
  exact h.choose_spec

include hc hR in
/-- A complexified right derivative of `F` at `Z` is `rd hG Z F`. -/
theorem rd_eq {F D : Elem G → J → N.C} {Z : I → I → N.C} (h : IsComplexRightDerivative hG F Z D) :
    rd hG Z F = D := by
  have h' : ∃ D, IsComplexRightDerivative hG F Z D := ⟨D, h⟩
  rw [rd, dite_eq_left h']
  exact isComplexRightDerivative_unique hG hc hR h'.choose_spec h

include hc hR in
/-- The derivative of a smooth function is smooth. -/
theorem isSmooth_rd [Fintype J] {F : Elem G → J → N.C} (hF : IsSmooth hG F) (Z : I → I → N.C) :
    IsSmooth hG (rd hG Z F) :=
  isSmooth_of_isComplexRightDerivative hG hc hF (rd_spec hG hR hF Z)

/-- The book's complexified right derivative of a smooth function is `rd hG Z F`. -/
theorem crd_eq_rd [TheoryLayer.FunctionsOnGroups.Claims] {F : Elem G → J → N.C} (hF : IsSmooth hG F)
    (Z : I → I → N.C) : complexRightDerivative hG hc hR F hF Z = rd hG Z F :=
  (rd_eq hG hc hR (TheoryLayer.Proofs.Logic.the_spec _)).symm

include hc hR in
/-- **Constant matrices commute with derivatives**: if `Σ_k T_k F̂_k = 0` on `G`, for smooth functions `F_k`, then
`Σ_k T_k (R_Z F_k)^ = 0` on `G`. -/
theorem rd_linear [Fintype K] [Fintype J] {F : K → Elem G → J → N.C} (hF : ∀ k, IsSmooth hG (F k))
    (Z : I → I → N.C) (T : K → Matrix J' J ℂ) (h : ∀ g, ∑ k, T k *ᵥ hat (F k) g = 0) (g : Elem G) :
    ∑ k, T k *ᵥ hat (rd hG Z (F k)) g = 0 :=
  complexRightDerivative_linear hG hc hR (fun k => rd_spec hG hR (hF k) Z) T h g

include hc hR in
/-- **A constant matrix commutes with derivatives**: if `Φ̂(g) = T F̂(g)` for all `g`, for smooth functions `F`, `Φ`,
then `(R_Z Φ)^(g) = T (R_Z F)^(g)` for all `g`. -/
theorem rd_const [Fintype J] [DecidableEq J] {F Φ : Elem G → J → N.C} (hF : IsSmooth hG F) (hΦ : IsSmooth hG Φ)
    (Z : I → I → N.C) (T : Matrix J J ℂ) (h : ∀ g, hat Φ g = T *ᵥ hat F g) (g : Elem G) :
    hat (rd hG Z Φ) g = T *ᵥ hat (rd hG Z F) g := by
  have h1 := rd_linear hG hc hR (F := fun b : Bool => cond b Φ F) (fun b => by cases b <;> assumption) Z
    (fun b : Bool => cond b (1 : Matrix J J ℂ) (-T)) (fun g => by
      rw [Fintype.sum_bool]
      show (1 : Matrix J J ℂ) *ᵥ hat Φ g + (-T) *ᵥ hat F g = 0
      rw [Matrix.one_mulVec, Matrix.neg_mulVec, h g, add_neg_cancel]) g
  rw [Fintype.sum_bool] at h1
  have h2 : hat (rd hG Z Φ) g + -(T *ᵥ hat (rd hG Z F) g) = 0 := by
    rw [← Matrix.neg_mulVec, ← Matrix.one_mulVec (hat (rd hG Z Φ) g)]
    exact h1
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h2)

include hc hR in
/-- **The commutator of derivatives**: `(R_Z R_W F)^ − (R_W R_Z F)^ = (R_{[Z, W]} F)^` for a smooth `F`. -/
theorem rd_bracket [Fintype J] {F : Elem G → J → N.C} (hF : IsSmooth hG F) (Z W : I → I → N.C) (g : Elem G) :
    hat (rd hG Z (rd hG W F)) g - hat (rd hG W (rd hG Z F)) g = hat (rd hG (bracket Z W) F) g := by
  funext a
  exact complexRightDerivative_bracket hG hc hR hF (rd_spec hG hR hF W)
    (rd_spec hG hR (isSmooth_rd hG hc hR hF W) Z) (rd_spec hG hR hF Z)
    (rd_spec hG hR (isSmooth_rd hG hc hR hF Z) W) (rd_spec hG hR hF (bracket Z W)) g a

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
