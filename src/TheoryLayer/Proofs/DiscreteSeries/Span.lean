import Mathlib

/-!
# From one coefficient to all coefficients (Mathlib only)

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. Let `P` be a space of functions on a
group `K`, invariant under translations on both sides, and `ρ` a representation of `K` by matrices whose restriction
to a subgroup `H` is irreducible. If `P` contains one non-zero coefficient `k ↦ ℓ(ρ(k) u) Q(k)` (times a function `Q`
invariant under `H`), then it contains every `k ↦ ρ(k)_{a a'} Q(k)` (`mem_of_coeff`): the vectors `ρ(h) u` span, and
so do the functionals `ℓ ∘ ρ(h)` (by duality).
-/

noncomputable section

open Matrix

namespace TheoryLayer.Proofs.DiscreteSeries.Span

variable {K : Type} [Group K] {d : Type} [Fintype d] [DecidableEq d]

/-- The function `k ↦ (y ⬝ ρ(k) v) Q(k)`, linear in `v`. -/
def coefMap (ρ : K → Matrix d d ℂ) (Q : K → ℂ) (y : d → ℂ) : (d → ℂ) →ₗ[ℂ] (K → ℂ) where
  toFun v := fun k => (y ⬝ᵥ (ρ k *ᵥ v)) * Q k
  map_add' v v' := by funext k; simp [mulVec_add, dotProduct_add, add_mul]
  map_smul' c v := by funext k; simp [mulVec_smul, dotProduct_smul, mul_assoc]

/-- **A subspace invariant under an irreducible representation and containing a non-zero vector is everything.** -/
theorem span_orbit_eq_top (ρ : K → Matrix d d ℂ) (hmul : ∀ a b, ρ (a * b) = ρ a * ρ b) (hone : ρ 1 = 1)
    (H : Subgroup K) (hirr : ∀ S : Submodule ℂ (d → ℂ), (∀ h ∈ H, ∀ v ∈ S, ρ h *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    {u : d → ℂ} (hu : u ≠ 0) : Submodule.span ℂ {v | ∃ h ∈ H, v = ρ h *ᵥ u} = ⊤ := by
  set S := Submodule.span ℂ {v | ∃ h ∈ H, v = ρ h *ᵥ u}
  have hinv : ∀ h ∈ H, ∀ v ∈ S, ρ h *ᵥ v ∈ S := by
    intro h hh v hv
    have hle : S ≤ S.comap (Matrix.mulVecLin (ρ h)) := by
      rw [Submodule.span_le]
      rintro _ ⟨h', hh', rfl⟩
      show ρ h *ᵥ (ρ h' *ᵥ u) ∈ S
      rw [mulVec_mulVec, ← hmul]
      exact Submodule.subset_span ⟨h * h', H.mul_mem hh hh', rfl⟩
    exact hle hv
  rcases hirr S hinv with h | h
  · exfalso
    apply hu
    have : u ∈ S := Submodule.subset_span ⟨1, H.one_mem, by rw [hone, one_mulVec]⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this
  · exact h


/-- **From one coefficient to all coefficients.** -/
theorem mem_of_coeff (P : Submodule ℂ (K → ℂ)) (hP : ∀ c ∈ P, ∀ k₁ k₂ : K, (fun k => c (k₁ * k * k₂)) ∈ P)
    (ρ : K → Matrix d d ℂ) (hmul : ∀ a b, ρ (a * b) = ρ a * ρ b) (hone : ρ 1 = 1) (H : Subgroup K)
    (hirr : ∀ S : Submodule ℂ (d → ℂ), (∀ h ∈ H, ∀ v ∈ S, ρ h *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    (Q : K → ℂ) (hQ : ∀ h ∈ H, ∀ k, Q (h * k) = Q k ∧ Q (k * h) = Q k) {ℓ u : d → ℂ} (hℓ : ℓ ≠ 0) (hu : u ≠ 0)
    (hm : coefMap ρ Q ℓ u ∈ P) : ∀ a a', (fun k => ρ k a a' * Q k) ∈ P := by
  -- the functionals `ℓ ∘ ρ(h₁)`
  have hB : ∀ h₁ ∈ H, ∀ v, coefMap ρ Q (ℓ ᵥ* ρ h₁) v ∈ P := by
    intro h₁ hh₁ v
    have hspan := span_orbit_eq_top ρ hmul hone H hirr hu
    have hle : Submodule.span ℂ {v | ∃ h ∈ H, v = ρ h *ᵥ u} ≤ P.comap (coefMap ρ Q (ℓ ᵥ* ρ h₁)) := by
      rw [Submodule.span_le]
      rintro _ ⟨h₂, hh₂, rfl⟩
      show coefMap ρ Q (ℓ ᵥ* ρ h₁) (ρ h₂ *ᵥ u) ∈ P
      have := hP _ hm h₁ h₂
      convert this using 1
      funext k
      simp only [coefMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hmul, hmul, (hQ h₂ hh₂ _).2, (hQ h₁ hh₁ _).1]
    rw [hspan] at hle
    exact hle Submodule.mem_top
  -- the space of good functionals
  let Y : Submodule ℂ (d → ℂ) :=
    { carrier := {y | ∀ v, coefMap ρ Q y v ∈ P}
      add_mem' := fun {y y'} hy hy' v => by
        have e : coefMap ρ Q (y + y') v = coefMap ρ Q y v + coefMap ρ Q y' v := by
          funext k; simp [coefMap, add_dotProduct, add_mul]
        rw [e]; exact P.add_mem (hy v) (hy' v)
      zero_mem' := fun v => by
        have e : coefMap ρ Q 0 v = 0 := by funext k; simp [coefMap]
        rw [e]; exact P.zero_mem
      smul_mem' := fun c y hy v => by
        have e : coefMap ρ Q (c • y) v = c • coefMap ρ Q y v := by
          funext k; simp [coefMap, smul_dotProduct, mul_assoc]
        rw [e]; exact P.smul_mem c (hy v) }
  have hmemY : ∀ y, y ∈ Y ↔ ∀ v, coefMap ρ Q y v ∈ P := fun y => Iff.rfl
  have hYinv : ∀ h ∈ H, ∀ y ∈ Y, y ᵥ* ρ h ∈ Y := by
    intro h hh y hy v
    have := hP _ (hy v) h 1
    convert this using 1
    funext k
    simp only [coefMap, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
    rw [← dotProduct_mulVec, mulVec_mulVec, hmul, (hQ h hh _).1]
  have hℓY : ℓ ∈ Y := by
    have := hB 1 H.one_mem
    rwa [hone, vecMul_one] at this
  have hY : Y = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfY⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    let v : d → ℂ := fun a => f (Pi.single a 1)
    have hfv : ∀ y, f y = y ⬝ᵥ v := by
      intro y
      conv_lhs => rw [pi_eq_sum_univ y]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, v]
      congr 1
      funext x
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hvY : ∀ y ∈ Y, y ⬝ᵥ v = 0 := fun y hy => by
      rw [← hfv]
      exact (Submodule.eq_bot_iff _).1 hfY (f y) ⟨y, hy, rfl⟩
    let W : Submodule ℂ (d → ℂ) :=
      { carrier := {x | ∀ y ∈ Y, y ⬝ᵥ x = 0}
        add_mem' := fun hx hx' y hy => by rw [dotProduct_add, hx y hy, hx' y hy, add_zero]
        zero_mem' := fun y _ => dotProduct_zero y
        smul_mem' := fun c x hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero] }
    rcases hirr W (fun h hh x hx y hy => by rw [dotProduct_mulVec]; exact hx _ (hYinv h hh y hy)) with hW | hW
    · have hv0 : v = 0 := (Submodule.mem_bot ℂ).1 (hW ▸ (show v ∈ W from hvY))
      apply hf0
      refine LinearMap.ext fun y => ?_
      rw [hfv, hv0, dotProduct_zero]
      rfl
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 hℓ
      have := (show (Pi.single a 1 : d → ℂ) ∈ W from hW ▸ Submodule.mem_top) ℓ hℓY
      rw [dotProduct_single, mul_one] at this
      exact ha this
  intro a a'
  have := (show (Pi.single a 1 : d → ℂ) ∈ Y from hY ▸ Submodule.mem_top) (Pi.single a' 1)
  convert this using 1
  funext k
  simp [coefMap, single_dotProduct]

end TheoryLayer.Proofs.DiscreteSeries.Span
