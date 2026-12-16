import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Pieri.Spectrum

/-!
# Sub-blocks of a unitary highest weight module

Untrusted proof code. Pure linear algebra.

Let `(M, E, v, a)` be a unitary highest weight module of `gl_p` (`IsUnitaryHW`) and `P` a set of rows. Let `M_P`
(`subMod E v P`) be the smallest subspace of `M` containing `v` and stable under all `E_ab` with `a, b ∈ P`, with the
restricted inner product and the restricted operators (`subE`).

* `IsUnitaryHW.subBlock`: `(M_P, E|_P, v, a|_P)` is a unitary highest weight module for the rows `P`.
* `subMod_vanish`: a family of operators `E_ml`, `(m, l) ∈ R`, which kill `v` and whose commutators with the `E_ab`,
  `a, b ∈ P`, are again in the family, kill `M_P`. Two cases are used:
  - `P = {y | y ≤ k}`: `E_ml z = 0` for `z ∈ M_P`, `m ∈ P`, `l ∉ P` (`[E_ml, E_ab] = −δ_bm E_al`);
  - `P = {y | i ≤ y}`: `E_mj z = 0` for `z ∈ M_P`, `m ∉ P`, `j ∈ P` (`[E_mj, E_ab] = δ_ja E_mb`).
* `hasEigenvalue_act_transpose_of_sub`: if `E_ml` kills `M_P` for `m ∈ P`, `l ∉ P`, then every eigenvalue of
  `act 𝔸ᵀ_P` on `P → M_P` is an eigenvalue of `act 𝔸ᵀ` on `n → M`: extend an eigenvector by zero; the components
  `Σ_{j ∈ P} E_ji w_j` of its image vanish for `i ∉ P`.
* `hasEigenvalue_act_of_sub`: if `E_mj` kills `M_P` for `m ∉ P`, `j ∈ P`, then every eigenvalue of `act 𝔸_P` is an
  eigenvalue of `act 𝔸`, by the same argument for `Σ_{j ∈ P} E_mj w_j`.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.Pieri

open Matrix Polynomial
open scoped InnerProductSpace

section SubBlock

variable {n : Type} [Fintype n] [LinearOrder n] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  (E : n → n → Module.End ℂ M) (v : M) (P : n → Prop)

/-- The smallest subspace containing `v` and stable under all `E_ab` with `a, b ∈ P`. -/
def subMod : Submodule ℂ M := sInf {W | v ∈ W ∧ ∀ a b, P a → P b → ∀ x ∈ W, E a b x ∈ W}

omit [Fintype n] [LinearOrder n] in
theorem self_mem_subMod : v ∈ subMod E v P :=
  (Submodule.mem_sInf).2 fun _ hW => hW.1

omit [Fintype n] [LinearOrder n] in
theorem subMod_stable {a b : n} (ha : P a) (hb : P b) : ∀ x ∈ subMod E v P, E a b x ∈ subMod E v P := by
  intro x hx
  rw [subMod, Submodule.mem_sInf] at hx ⊢
  exact fun W hW => hW.2 a b ha hb x (hx W hW)

omit [Fintype n] [LinearOrder n] in
variable {E v P} in
theorem subMod_le {W : Submodule ℂ M} (hv : v ∈ W) (hW : ∀ a b, P a → P b → ∀ x ∈ W, E a b x ∈ W) :
    subMod E v P ≤ W :=
  sInf_le ⟨hv, hW⟩

/-- The operators `E_ab`, `a, b ∈ P`, restricted to `M_P`. -/
def subE (a b : {y // P y}) : Module.End ℂ (subMod E v P) :=
  (E a.1 b.1).restrict (subMod_stable E v P a.2 b.2)

omit [Fintype n] [LinearOrder n] in
theorem subE_apply (a b : {y // P y}) (x : subMod E v P) : ((subE E v P a b x : subMod E v P) : M) = E a.1 b.1 x :=
  rfl

omit [Fintype n] in
variable {E v} in
/-- **The sub-block of a unitary highest weight module is a unitary highest weight module.** -/
theorem IsUnitaryHW.subBlock {a : n → ℤ} (h : IsUnitaryHW E v a) :
    IsUnitaryHW (subE E v P) ⟨v, self_mem_subMod E v P⟩ (fun y => a y.1) where
  gl := by
    intro a b c d
    refine LinearMap.ext fun x => Subtype.ext ?_
    have key := comm_apply h.gl a.1 b.1 c.1 d.1 (x : M)
    by_cases h1 : b = c <;> by_cases h2 : d = a
    · have e1 : b.1 = c.1 := congrArg Subtype.val h1
      have e2 : d.1 = a.1 := congrArg Subtype.val h2
      rw [ite_eq_left e1, ite_eq_left e2] at key
      rw [ite_eq_left h1, ite_eq_left h2]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, subE_apply, key]
      abel
    · have e1 : b.1 = c.1 := congrArg Subtype.val h1
      have e2 : ¬ d.1 = a.1 := fun e => h2 (Subtype.ext e)
      rw [ite_eq_left e1, ite_eq_right e2] at key
      rw [ite_eq_left h1, ite_eq_right h2]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, subE_apply, key,
        LinearMap.zero_apply, Submodule.coe_zero]
      abel
    · have e1 : ¬ b.1 = c.1 := fun e => h1 (Subtype.ext e)
      have e2 : d.1 = a.1 := congrArg Subtype.val h2
      rw [ite_eq_right e1, ite_eq_left e2] at key
      rw [ite_eq_right h1, ite_eq_left h2]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, subE_apply, key,
        LinearMap.zero_apply, Submodule.coe_zero]
      abel
    · have e1 : ¬ b.1 = c.1 := fun e => h1 (Subtype.ext e)
      have e2 : ¬ d.1 = a.1 := fun e => h2 (Subtype.ext e)
      rw [ite_eq_right e1, ite_eq_right e2] at key
      rw [ite_eq_right h1, ite_eq_right h2]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, subE_apply, key,
        LinearMap.zero_apply, Submodule.coe_zero]
      abel
  adj := fun i j x y => h.adj i.1 j.1 x y
  ne_zero := fun h0 => h.ne_zero (congrArg Subtype.val h0)
  weight := fun k => Subtype.ext (h.weight k.1)
  raise := fun i j hij => Subtype.ext (h.raise i.1 j.1 hij)
  cyclic := by
    intro W hv hW
    have hle : subMod E v P ≤ W.map (subMod E v P).subtype := by
      refine subMod_le ⟨⟨v, self_mem_subMod E v P⟩, hv, rfl⟩ ?_
      rintro a b ha hb _ ⟨x, hx, rfl⟩
      exact ⟨subE E v P ⟨a, ha⟩ ⟨b, hb⟩ x, hW _ _ x hx, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hxy⟩ := hle x.2
    have hyx : y = x := Subtype.ext hxy
    exact hyx ▸ hy

omit [Fintype n] in
variable {E v P} in
/-- Operators `E_ml`, `(m, l) ∈ R`, which kill `v` and whose commutators with the `E_ab`, `a, b ∈ P`, stay in the
family, kill `M_P`. -/
theorem subMod_vanish (hE : Crossing.IsGlFamily E) (R : n → n → Prop) (hv : ∀ m l, R m l → E m l v = 0)
    (hR1 : ∀ m l b, R m l → P l → P b → R m b) (hR2 : ∀ m l a, R m l → P m → P a → R a l) :
    ∀ z ∈ subMod E v P, ∀ m l, R m l → E m l z = 0 := by
  let W : Submodule ℂ M :=
    { carrier := {z | ∀ m l, R m l → E m l z = 0}
      add_mem' := fun {x y} hx hy m l hml => by rw [map_add, hx m l hml, hy m l hml, add_zero]
      zero_mem' := fun m l _ => map_zero _
      smul_mem' := fun c x hx m l hml => by rw [map_smul, hx m l hml, smul_zero] }
  have hle : subMod E v P ≤ W := by
    refine subMod_le hv ?_
    intro a b ha hb x hx m l hml
    rw [comm_apply hE, hx m l hml, map_zero, zero_add]
    have h1 : (if l = a then E m b x else 0) = 0 := by
      split_ifs with hla
      · exact hx m b (hR1 m l b hml (hla ▸ ha) hb)
      · rfl
    have h2 : (if b = m then E a l x else 0) = 0 := by
      split_ifs with hbm
      · exact hx a l (hR2 m l a hml (hbm ▸ hb) ha)
      · rfl
    rw [h1, h2, sub_zero]
  exact fun z hz => hle hz

omit [Fintype n] in
variable {E v} in
/-- For `P = {y | y ≤ k}`: `E_ml` kills `M_P` when `m ∈ P`, `l ∉ P`. -/
theorem subMod_vanish_le {a : n → ℤ} (h : IsUnitaryHW E v a) (k : n) :
    ∀ z ∈ subMod E v (fun y => y ≤ k), ∀ m l, m ≤ k → ¬ l ≤ k → E m l z = 0 := by
  intro z hz m l hm hl
  refine subMod_vanish h.gl (fun m l => m ≤ k ∧ ¬ l ≤ k) ?_ ?_ ?_ z hz m l ⟨hm, hl⟩
  · rintro m l ⟨hm, hl⟩
    exact h.raise m l (lt_of_le_of_lt hm (not_le.1 hl))
  · rintro m l b ⟨_, hl⟩ hl' _
    exact absurd hl' hl
  · rintro m l a ⟨_, hl⟩ _ ha
    exact ⟨ha, hl⟩

omit [Fintype n] in
variable {E v} in
/-- For `P = {y | i ≤ y}`: `E_mj` kills `M_P` when `m ∉ P`, `j ∈ P`. -/
theorem subMod_vanish_ge {a : n → ℤ} (h : IsUnitaryHW E v a) (i : n) :
    ∀ z ∈ subMod E v (fun y => i ≤ y), ∀ m j, ¬ i ≤ m → i ≤ j → E m j z = 0 := by
  intro z hz m j hm hj
  refine subMod_vanish h.gl (fun m j => ¬ i ≤ m ∧ i ≤ j) ?_ ?_ ?_ z hz m j ⟨hm, hj⟩
  · rintro m j ⟨hm, hj⟩
    exact h.raise m j (lt_of_lt_of_le (not_le.1 hm) hj)
  · rintro m j b ⟨hm, _⟩ _ hb
    exact ⟨hm, hb⟩
  · rintro m j a ⟨hm, _⟩ hm' _
    exact absurd hm' hm

variable [DecidablePred P]

/-- Extension by zero of a vector of `P → M_P` to a vector of `n → M`. -/
def extendZero (w : {y // P y} → subMod E v P) : n → M :=
  fun i => if hi : P i then (w ⟨i, hi⟩ : M) else 0

omit [Fintype n] [LinearOrder n] in
theorem extendZero_apply_mem (w : {y // P y} → subMod E v P) (j : {y // P y}) :
    extendZero E v P w j.1 = (w j : M) := by
  rw [extendZero, dite_eq_left j.2]

omit [Fintype n] [LinearOrder n] in
theorem extendZero_apply_not (w : {y // P y} → subMod E v P) {i : n} (hi : ¬ P i) :
    extendZero E v P w i = 0 := by
  rw [extendZero, dite_eq_right hi]

omit [Fintype n] [LinearOrder n] in
theorem extendZero_ne_zero {w : {y // P y} → subMod E v P} (hw : w ≠ 0) : extendZero E v P w ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  intro h0
  apply hj
  have h1 := congrFun h0 j.1
  rw [extendZero_apply_mem] at h1
  exact Subtype.ext h1

omit [LinearOrder n] [InnerProductSpace ℂ M] in
/-- A sum over all rows of a function supported on `P` is a sum over `P`. -/
theorem sum_eq_sum_subtype (g : n → M) (hg : ∀ j, ¬ P j → g j = 0) : ∑ j, g j = ∑ j : {y // P y}, g j.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) g]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => hg j ?_).symm
  simpa using hj

/-- **Eigenvalues of `act 𝔸ᵀ` of a sub-block** are eigenvalues of `act 𝔸ᵀ`, if `E_ml` kills `M_P` for `m ∈ P`,
`l ∉ P`. -/
theorem hasEigenvalue_act_transpose_of_sub (hvan : ∀ z ∈ subMod E v P, ∀ m l, P m → ¬ P l → E m l z = 0) (z : ℂ)
    (hz : (act (of (subE E v P))ᵀ).HasEigenvalue z) : (act (of E)ᵀ).HasEigenvalue z := by
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 := Module.End.mem_eigenspace_iff.1 hw.1
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := extendZero E v P w)
    ⟨Module.End.mem_eigenspace_iff.2 (funext fun i => ?_), extendZero_ne_zero E v P hw.2⟩
  rw [act_apply, Pi.smul_apply]
  simp only [transpose_apply, of_apply]
  rw [sum_eq_sum_subtype P (fun j => E j i (extendZero E v P w j))
    (fun j hj => by rw [extendZero_apply_not E v P w hj, map_zero])]
  simp only [extendZero_apply_mem]
  by_cases hi : P i
  · have h1 := congrArg Subtype.val (congrFun hw1 ⟨i, hi⟩)
    rw [act_apply] at h1
    simp only [transpose_apply, of_apply, Submodule.coe_sum, subE_apply, Pi.smul_apply, Submodule.coe_smul] at h1
    rw [h1, extendZero, dite_eq_left hi]
  · rw [extendZero_apply_not E v P w hi, smul_zero]
    exact Finset.sum_eq_zero fun j _ => hvan _ (w j).2 j.1 i j.2 hi

/-- **Eigenvalues of `act 𝔸` of a sub-block** are eigenvalues of `act 𝔸`, if `E_mj` kills `M_P` for `m ∉ P`,
`j ∈ P`. -/
theorem hasEigenvalue_act_of_sub (hvan : ∀ z ∈ subMod E v P, ∀ m j, ¬ P m → P j → E m j z = 0) (z : ℂ)
    (hz : (act (of (subE E v P))).HasEigenvalue z) : (act (of E)).HasEigenvalue z := by
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 := Module.End.mem_eigenspace_iff.1 hw.1
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := extendZero E v P w)
    ⟨Module.End.mem_eigenspace_iff.2 (funext fun i => ?_), extendZero_ne_zero E v P hw.2⟩
  rw [act_apply, Pi.smul_apply]
  simp only [of_apply]
  rw [sum_eq_sum_subtype P (fun j => E i j (extendZero E v P w j))
    (fun j hj => by rw [extendZero_apply_not E v P w hj, map_zero])]
  simp only [extendZero_apply_mem]
  by_cases hi : P i
  · have h1 := congrArg Subtype.val (congrFun hw1 ⟨i, hi⟩)
    rw [act_apply] at h1
    simp only [of_apply, Submodule.coe_sum, subE_apply, Pi.smul_apply, Submodule.coe_smul] at h1
    rw [h1, extendZero, dite_eq_left hi]
  · rw [extendZero_apply_not E v P w hi, smul_zero]
    exact Finset.sum_eq_zero fun j _ => hvan _ (w j).2 i j.1 hi j.2

end SubBlock

end TheoryLayer.Proofs.DiscreteSeries.Pieri
