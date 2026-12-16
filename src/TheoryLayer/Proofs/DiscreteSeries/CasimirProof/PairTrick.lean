import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Staircase

/-!
# The staircase lemma for two families with a common inhomogeneous term

Untrusted proof code. Mathlib and the staircase lemma (`Staircase.lean`) only.

**Data.** As in the staircase lemma: finite index sets `I`, `J`; distinct complex nodes `ξ⁻_i, ξ⁺_i` and
`η⁺_j, η⁻_j`; real numbers `x_i ≠ y_j`. A complex vector space `E` with two vectors `φ`, `φ₀`, and two systems of
coefficients `(w, u)` and `(w₀, u₀)` in `E` with `w_ij = w₀_ij = 0` whenever `y_j < x_i` and `u_ij = u₀_ij = 0`
whenever `x_i < y_j`.

**Statement** (`pair_trick`). Suppose that for all complex `z`, `t` there is a complex number `ζ` with

`Σ w_ij Π_{i' ≠ i} (z − ξ⁻_i') Π_{j' ≠ j} (t − η⁺_j') = Σ u_ij Π_{i' ≠ i} (z − ξ⁺_i') Π_{j' ≠ j} (t − η⁻_j') + ζ φ`

and the same identity for `w₀`, `u₀`, `φ₀` **with the same `ζ`**. Then there is one complex number `c` with
`Σ_{i,j} w_ij = c φ` and `Σ_{i,j} w₀_ij = c φ₀`.

**Proof.** In the quotient of `E × E` by the line of `(φ, φ₀)` the pairs `(w_ij, w₀_ij)`, `(u_ij, u₀_ij)` satisfy the
assumption of the staircase lemma, so all `(w_ij, w₀_ij)` are multiples `c_ij (φ, φ₀)`; put `c = Σ c_ij`.
-/

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open Finset
open TheoryLayer.Proofs.DiscreteSeries.Staircase (staircase_module)

/-- **The pair trick**: the staircase lemma for two families whose identities have inhomogeneous terms `ζ φ`, `ζ φ₀`
with the same `ζ`. -/
theorem pair_trick {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {E : Type*}
    [AddCommGroup E] [Module ℂ E] {ξm ξp : I → ℂ} {ηp ηm : J → ℂ} {x : I → ℝ} {y : J → ℝ}
    (hξm : Function.Injective ξm) (hξp : Function.Injective ξp) (hξ : ∀ i i', ξm i ≠ ξp i')
    (hηp : Function.Injective ηp) (hηm : Function.Injective ηm) (hη : ∀ j j', ηp j ≠ ηm j')
    (hxy : ∀ i j, x i ≠ y j) (φ φ₀ : E) {w w₀ u u₀ : I → J → E}
    (hw : ∀ i j, y j < x i → w i j = 0) (hw₀ : ∀ i j, y j < x i → w₀ i j = 0)
    (hu : ∀ i j, x i < y j → u i j = 0) (hu₀ : ∀ i j, x i < y j → u₀ i j = 0)
    (h : ∀ z t : ℂ, ∃ ζ : ℂ,
      (∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξm i')) * ∏ j' ∈ univ.erase j, (t - ηp j')) • w i j =
        ∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξp i')) * ∏ j' ∈ univ.erase j, (t - ηm j')) • u i j + ζ • φ) ∧
      (∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξm i')) * ∏ j' ∈ univ.erase j, (t - ηp j')) • w₀ i j =
        ∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξp i')) * ∏ j' ∈ univ.erase j, (t - ηm j')) • u₀ i j + ζ • φ₀)) :
    ∃ c : ℂ, ∑ i, ∑ j, w i j = c • φ ∧ ∑ i, ∑ j, w₀ i j = c • φ₀ := by
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℂ (E × E), S = Submodule.span ℂ {(φ, φ₀)} := ⟨_, rfl⟩
  have hΦ : S.mkQ (φ, φ₀) = 0 := by
    rw [hS]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
  have key := staircase_module (V := (E × E) ⧸ S) hξm hξp hξ hηp hηm hη hxy
    (w := fun i j => S.mkQ (w i j, w₀ i j)) (u := fun i j => S.mkQ (u i j, u₀ i j))
    (fun i j hij => by
      rw [hw i j hij, hw₀ i j hij]
      exact map_zero S.mkQ)
    (fun i j hij => by
      rw [hu i j hij, hu₀ i j hij]
      exact map_zero S.mkQ)
    (fun z t => by
      obtain ⟨ζ, h1, h2⟩ := h z t
      have e : ∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξm i')) * ∏ j' ∈ univ.erase j, (t - ηp j')) •
          (w i j, w₀ i j) =
          ∑ i, ∑ j, ((∏ i' ∈ univ.erase i, (z - ξp i')) * ∏ j' ∈ univ.erase j, (t - ηm j')) • (u i j, u₀ i j) +
            ζ • (φ, φ₀) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_add]
          exact h1
        · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_add]
          exact h2
      have e' := congrArg S.mkQ e
      simp only [map_sum, map_smul, map_add, hΦ, smul_zero, add_zero] at e'
      exact e')
  have hex : ∀ i j, ∃ c : ℂ, c • (φ, φ₀) = (w i j, w₀ i j) := fun i j => by
    have h1 : (w i j, w₀ i j) ∈ S := (Submodule.Quotient.mk_eq_zero S).1 (congrFun (congrFun key.1 i) j)
    rw [hS] at h1
    exact Submodule.mem_span_singleton.1 h1
  choose c hc using hex
  refine ⟨∑ i, ∑ j, c i j, ?_, ?_⟩
  · simp only [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (congrArg Prod.fst (hc i j)).symm
  · simp only [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (congrArg Prod.snd (hc i j)).symm

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
