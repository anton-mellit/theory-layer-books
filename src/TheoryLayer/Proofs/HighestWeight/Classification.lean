import Mathlib
import TheoryLayer.Proofs.HighestWeight.Unique
import TheoryLayer.Proofs.HighestWeight.Weights

/-!
# The conjectures of the book `TheoryLayer.Books.HighestWeight`

Untrusted proof code.

* `characterExistsUnique`: **exactly one character** for each dominant weight, from the claims of existence and
  uniqueness and the fact that isomorphic representations have the same character.
* `irreducibleHasHighestWeight`: **classification**. Let `ρ` be irreducible, `π = repMatrix ρ`, `R(Z) = dπ(Z)`.
  - *Existence of a highest weight vector.* Let `T = R(diag f)` with `f k` the position of `k`. Choose an eigenvalue
    `μ₀` of `T` of minimal real part. The operators `R(E_{kk})` commute with each other and with `T`, so they have a
    common eigenvector `v` in the `μ₀`-eigenspace of `T` (`exists_common_eigenvector`). Their eigenvalues are integers
    since `exp(2πi R(E_{kk})) = π(exp(2πi E_{kk})) = 1` (`int_of_eigen`), and `v` is a weight vector in the sense of
    the book (`isWeightVector_of`: `π(diag(e^{iθ} at k)) = exp(θ i R(E_{kk}))`). A raising operator `R(E_{ij})` maps
    `v` into the eigenspace of `T` of eigenvalue `μ₀ + f i − f j`, which has smaller real part; so it kills `v`.
  - *Proportionality.* A highest weight vector `x` generates everything (`gen_invariant`, invariance under the group
    from invariance under the Lie algebra, irreducibility). The eigenvalues of `T` on `gen x` are `h₀(x) + s` with
    `s ∈ ℕ` (`eigenvalue_of_mem_gen`); applied to two highest weight vectors in both directions this gives
    `h₀(x) = h₀(y)`, and then `y` is a multiple of `x` (`eq_smul_of_mem_gen'`).
  - *Dominance.* For `i < j`, `E_{ij}`, `E_{ji}`, `E_{ii} − E_{jj}` is an `sl₂`-triple and the highest weight vector
    has eigenvalue `w i − w j` for `E_{ii} − E_{jj}`; it is a natural number (`sl2_nat`).
-/

namespace TheoryLayer.Proofs.HighestWeight

open TheoryLayer.Numbers (NumberSystem)
open TheoryLayer.Sets (Elem)
open TheoryLayer.LinearAlgebra (apply)
open TheoryLayer.Representations (IsIrreducible zero)
open TheoryLayer.LieAlgebra (complexDerivative)
open TheoryLayer.HighestWeight (Index Weight diagonalAt elementary Un IsRepresentationOfUn IsWeightVector
  IsHighestWeightVector)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2
open TheoryLayer.Proofs.Representations (isIrreducible_iff complexEquiv)
open TheoryLayer.Proofs.LieAlgebra (repMatrix repMatrix_val isContRep_repMatrix toMatrix_complexDerivative
  IsContRep unitarySet dC dCLin dCLin_apply dC_smul dC_bracket dC_of_skew expCurve rep_expCurve)
open scoped Matrix

/-! ## Exactly one character -/

/-- **Exactly one character.** For every dominant weight there is exactly one function on `U(n)` which is the
character of an irreducible representation with a highest weight vector of that weight. -/
theorem characterExistsUnique [TheoryLayer.LieAlgebra.Claims] : TheoryLayer.HighestWeight.CharacterExistsUnique := by
  intro N n _ w hw
  obtain ⟨J, hJ, ρ, hρ, hirr, hw'⟩ := highestWeightExists N n w hw
  refine ⟨_, ⟨J, hJ, ρ, hρ, hirr, hw', rfl⟩, ?_⟩
  rintro χ ⟨J', hJ', ρ', hρ', hirr', hw'', rfl⟩
  exact TheoryLayer.Proofs.Representations.isomorphicSameCharacter N _ J' J ρ' ρ
    (highestWeightUnique N n J' J ρ' ρ hρ' hρ w hirr' hw'' hirr hw')

/-! ## Analytic lemmas -/

section Analytic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
  {π : Matrix ι ι ℂ → Matrix J J ℂ}

/-- `exp(t D) v = e^{t c} v` for an eigenvector `v` of `D` of eigenvalue `c`. -/
theorem expCurve_mulVec_of_eigen {K : Type} [Fintype K] [DecidableEq K] (D : Matrix K K ℂ) (v : K → ℂ) (c : ℂ)
    (h : D *ᵥ v = c • v) (t : ℝ) : expCurve D t *ᵥ v = Complex.exp (t * c) • v := by
  have e : (t • D : Matrix K K ℂ) = (t : ℂ) • D := by
    ext a b
    simp [Complex.real_smul]
  have h1 := hasSum_exp_mulVec ((t : ℂ) • D) v
  have hp : ∀ k : ℕ, ((t : ℂ) • D) ^ k *ᵥ v = ((t : ℂ) * c) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, h, smul_smul,
        smul_smul, pow_succ']
      ring_nf
  simp only [hp] at h1
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * c)).smul_const v
  simp only [smul_assoc] at h2
  rw [show expCurve D t = NormedSpace.exp ((t : ℂ) • D) from by rw [← e]; rfl, h1.unique h2,
    Complex.exp_eq_exp_ℂ]

/-- **The eigenvalues of `dπ(E_{kk})` are integers**: `exp(2πi dπ(E_{kk})) = π(1) = 1`. -/
theorem int_of_eigen (hπ : IsContRep π) (k : ι) (v : J → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (h : dC π (E k k) *ᵥ v = μ • v) : ∃ m : ℤ, μ = m := by
  have hX := isSkew_I_E k
  have h2pi : expCurve (Complex.I • E k k) (2 * Real.pi) = 1 := by
    rw [expCurve_I_E]
    have : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [this]
    simp
  have h1 := rep_expCurve hπ hX (2 * Real.pi)
  rw [h2pi, hπ.map_one, ← dC_of_skew hπ hX, dC_smul hπ] at h1
  have h3 := expCurve_mulVec_of_eigen (Complex.I • dC π (E k k)) v (Complex.I * μ)
    (by rw [Matrix.smul_mulVec, h, smul_smul]) (2 * Real.pi)
  rw [← h1, Matrix.one_mulVec] at h3
  have h4 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (Complex.I * μ)) = 1 := by
    by_contra hne
    apply hv
    have : (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (Complex.I * μ)) - 1) • v = 0 := by
      rw [sub_smul, ← h3, one_smul, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h4
  refine ⟨m, ?_⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast at hm
  apply mul_left_cancel₀ hpi
  linear_combination hm

/-- **A subspace invariant under the Lie algebra is invariant under the group.** -/
theorem mem_of_lie_invariant' (hπ : IsContRep π) (S : Submodule ℂ (J → ℂ))
    (hS : ∀ Z, ∀ u ∈ S, dC π Z *ᵥ u ∈ S) (g : Matrix ι ι ℂ) (hg : g ∈ unitarySet ι) (u : J → ℂ) (hu : u ∈ S) :
    π g *ᵥ u ∈ S :=
  (mem_of_lie_invariant hπ hπ (S.prod S) (fun Z p hp => by
    rw [pairRep_apply]; exact ⟨hS Z _ hp.1, hS Z _ hp.2⟩) g hg (u, u) ⟨hu, hu⟩).1

/-- The Lie algebra acting on `ℂᴶ` through `dπ`. -/
noncomputable def lieRep (hπ : IsContRep π) : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ (J → ℂ) :=
  (Matrix.toLin' : Matrix J J ℂ ≃ₗ[ℂ] _).toLinearMap ∘ₗ dCLin hπ

theorem lieRep_apply (hπ : IsContRep π) (Z : Matrix ι ι ℂ) (u : J → ℂ) : lieRep hπ Z u = dC π Z *ᵥ u := rfl

theorem isLieHom_lieRep (hπ : IsContRep π) : IsLieHom (lieRep hπ) := by
  intro Z W
  refine LinearMap.ext fun u => ?_
  show dC π (Z * W - W * Z) *ᵥ u = _
  rw [dC_bracket hπ]
  simp [lieRep_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

end Analytic

/-! ## From the Lie algebra back to the book -/

section Bridge

variable {N : NumberSystem} {J : Type} {n : N.Z} [TheoryLayer.Sets.Finite (Index N n)] [Fintype (Index N n)]
  [DecidableEq (Index N n)] [TheoryLayer.Sets.Finite J] [Fintype J] [DecidableEq J]

/-- **The converse of `weight_C`**: if `dρ(E_{kk}) v = m_k v` for all `k`, then `v` is a weight vector of weight
`m`: `ρ(diag(e^{iθ} at k)) = exp(θ i dρ(E_{kk}))`. -/
theorem isWeightVector_of (ρ : Un N n → J → J → N.C) (hρ : IsRepresentationOfUn ρ) (m : Weight N n)
    (v : J → N.C) (hv : ∀ k, dC (repMatrix ρ) (E k k) *ᵥ toVec v = ((intEquiv N.Z (m k) : ℤ) : ℂ) • toVec v) :
    IsWeightVector ρ m v := by
  intro i z t q ht hq
  have hπ := isContRep_repMatrix ρ hρ
  have hu : star (complexEquiv N z) * complexEquiv N z = 1 := unit_of_diagonalAt i z t ht
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hu
    exact zero_ne_one hu
  have hnorm : ‖complexEquiv N z‖ = 1 := by
    have h1 : ((‖complexEquiv N z‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hu, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have h2 : ‖complexEquiv N z‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, complexEquiv N z = Complex.exp (θ * Complex.I) :=
    ⟨Complex.arg (complexEquiv N z), by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (complexEquiv N z)]
      rw [hnorm, Complex.ofReal_one, one_mul]⟩
  have hmat : toMatrix N t.val = expCurve (Complex.I • E i i) θ := by
    rw [ht, toMatrix_diagonalAt, expCurve_I_E, ← hθ]
    ext a b
    by_cases hab : a = b <;> by_cases hai : a = i <;> simp [Matrix.diagonal_apply, hab, hai]
  have h1 : toMatrix N (ρ t) = expCurve (Complex.I • dC (repMatrix ρ) (E i i)) θ := by
    rw [← repMatrix_val, hmat, rep_expCurve hπ (isSkew_I_E i), ← dC_of_skew hπ (isSkew_I_E i), dC_smul hπ]
  have h2 := expCurve_mulVec_of_eigen (Complex.I • dC (repMatrix ρ) (E i i)) (toVec v) (Complex.I * ((intEquiv N.Z (m i) : ℤ) : ℂ))
    (by rw [Matrix.smul_mulVec, hv i, smul_smul]) θ
  have hq' : q = pw N z := isPowers_unique z hz q (pw N z) hq (isPowers_pw z hz)
  apply toVec_injective
  rw [apply_eq, ← mulVec_toVec, h1, h2]
  funext j
  have hmul : ∀ a b : N.C, TheoryLayer.Numbers.Arithmetic.mul a b = a * b := fun _ _ => rfl
  simp only [toVec, Pi.smul_apply, smul_eq_mul, hmul, map_mul, hq', pw, RingEquiv.apply_symm_apply, hθ]
  rw [← Complex.exp_int_mul]
  congr 2
  ring

/-- **The converse of `raising_C`.** -/
theorem raising_of [TheoryLayer.LieAlgebra.Claims] (ρ : Un N n → J → J → N.C) (hρ : IsRepresentationOfUn ρ)
    (v : J → N.C) (i j : Index N n) (h : dC (repMatrix ρ) (E i j) *ᵥ toVec v = 0) :
    apply (complexDerivative ρ hρ (elementary i j)) v = zero N := by
  apply toVec_injective
  have e := toMatrix_complexDerivative ρ hρ (elementary i j)
  rw [toMatrix_elementary] at e
  have h0 : toVec (zero N : J → N.C) = 0 := funext fun _ => map_zero _
  rw [apply_eq, ← mulVec_toVec, e, h0]
  convert h using 3
  ext a b
  by_cases hab : i = a ∧ j = b <;> simp [E, hab]

end Bridge

/-! ## Classification -/

/-- **Classification.** In an irreducible representation of `U(n)` there is a highest weight vector; any two are
multiples of each other; and their weight is dominant. -/
theorem irreducibleHasHighestWeight [TheoryLayer.LieAlgebra.Claims] :
    TheoryLayer.HighestWeight.IrreducibleHasHighestWeight := by
  classical
  intro N n _ J _ ρ hρ hirr
  have := finite_of_finite J
  have := finite_of_finite (Index N n)
  let := Fintype.ofFinite J
  let := Fintype.ofFinite (Index N n)
  have hπ : IsContRep (repMatrix ρ) := isContRep_repMatrix ρ hρ
  let f : Index N n → ℤ := fun a => intEquiv N.Z a.val
  have hf : Function.Injective f := fun a b h => Elem.ext' ((intEquiv N.Z).injective h)
  have hflt : ∀ a b : Index N n, f a < f b → a.val < b.val := fun a b h => (map_lt_map_iff (intEquiv N.Z)).1 h
  have hltf : ∀ a b : Index N n, a.val < b.val → f a < f b := fun a b h => (map_lt_map_iff (intEquiv N.Z)).2 h
  set R := lieRep hπ
  have hR : IsLieHom R := isLieHom_lieRep hπ
  have hdata : ∀ w v, IsHighestWeightVector ρ hρ w v →
      toVec v ≠ 0 ∧ (∀ k, R (E k k) (toVec v) = ((intEquiv N.Z (w k) : ℤ) : ℂ) • toVec v) ∧
        ∀ i j, f i < f j → R (E i j) (toVec v) = 0 := by
    rintro w v ⟨hv0, hvw, hvr⟩
    exact ⟨toVec_ne_zero hv0, fun k => weight_C ρ hρ w v hvw k,
      fun i j h => raising_C ρ hρ v i j (hvr i j (hflt i j h))⟩
  refine ⟨?_, ?_, ?_⟩
  · -- existence of a highest weight vector
    have hJ : Nontrivial (J → ℂ) := by
      obtain ⟨hn, -⟩ := (isIrreducible_iff N ρ).1 hirr
      have : Nonempty J := by
        by_contra h
        rw [not_nonempty_iff] at h
        obtain ⟨a, b, hab⟩ := hn
        exact hab (funext fun j => isEmptyElim j)
      infer_instance
    set T := R (Matrix.diagonal fun k => (f k : ℂ)) with hT
    obtain ⟨μ0, hμ0, hmin⟩ := Set.exists_min_image {μ | T.HasEigenvalue μ} Complex.re
      (Module.End.finite_hasEigenvalue T) (Module.End.exists_eigenvalue T)
    have hS : T.eigenspace μ0 ≠ ⊥ := Module.End.hasEigenvalue_iff.1 hμ0
    have hEcomm : ∀ a b : Index N n, E a a * E b b - E b b * E a a = 0 := by
      intro a b
      rw [E_mul_E, E_mul_E]
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    have hcomm : ∀ a b, R (E a a) * R (E b b) = R (E b b) * R (E a a) := fun a b => by
      have := hR (E a a) (E b b)
      rw [hEcomm, map_zero] at this
      exact sub_eq_zero.1 this.symm
    have hTH : ∀ a, ∀ u ∈ T.eigenspace μ0, R (E a a) u ∈ T.eigenspace μ0 := by
      intro a u hu
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      have := congrArg (fun F : Module.End ℂ (J → ℂ) => F u) (hR (Matrix.diagonal fun k => (f k : ℂ)) (E a a))
      rw [← hT] at this
      simp only [diagonal_bracket, sub_self, zero_smul, map_zero, LinearMap.zero_apply, LinearMap.sub_apply,
        Module.End.mul_apply, hu, map_smul] at this
      exact (sub_eq_zero.1 this.symm)
    obtain ⟨v, hvS, hv0, hvH⟩ := exists_common_eigenvector (fun a => R (E a a)) hcomm Finset.univ _ hS hTH
    choose μ hμ using fun a => hvH a (Finset.mem_univ a)
    choose m hm using fun a => int_of_eigen hπ a v hv0 (μ a) (hμ a)
    have hraise : ∀ i j, f i < f j → R (E i j) v = 0 := by
      intro i j hij
      by_contra hne
      have hv' := Module.End.mem_eigenspace_iff.1 hvS
      have h1 := congrArg (fun F : Module.End ℂ (J → ℂ) => F v) (hR (Matrix.diagonal fun k => (f k : ℂ)) (E i j))
      rw [← hT] at h1
      simp only [diagonal_bracket, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
        hv'] at h1
      have heig : T.HasEigenvalue (μ0 + ((f i : ℂ) - f j)) := by
        refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩
        rw [eq_sub_iff_add_eq] at h1
        rw [← h1, add_smul, add_comm]
      have h2 := hmin _ heig
      simp only [Complex.add_re, Complex.sub_re, Complex.intCast_re] at h2
      have h3 : ((f j : ℤ) : ℝ) ≤ f i := by linarith
      have h4 : f j ≤ f i := by exact_mod_cast h3
      omega
    let v' : J → N.C := fun j => (complexEquiv N).symm (v j)
    have hvv : toVec v' = v := funext fun j => (complexEquiv N).apply_symm_apply (v j)
    let w : Weight N n := fun k => (intEquiv N.Z).symm (m k)
    have hw : ∀ k, ((intEquiv N.Z (w k) : ℤ) : ℂ) = μ k := fun k => by simp [w, hm k]
    refine ⟨w, v', ?_, ?_, ?_⟩
    · intro h
      apply hv0
      rw [← hvv, h]
      funext j
      exact map_zero _
    · exact isWeightVector_of ρ hρ w v' fun k => by rw [hvv, hw]; exact hμ k
    · intro i j hij
      exact raising_of ρ hρ v' i j (by rw [hvv]; exact hraise i j (hltf i j hij))
  · -- proportionality
    intro w w' v v' hv hv'
    obtain ⟨hx0, hxw, hxr⟩ := hdata w v hv
    obtain ⟨hy0, hyw, hyr⟩ := hdata w' v' hv'
    have htop : ∀ (x : J → ℂ) (u : Index N n → ℂ), x ≠ 0 → (∀ k, R (E k k) x = u k • x) →
        (∀ i j, f i < f j → R (E i j) x = 0) → gen f R x = ⊤ := by
      intro x u hx0 hxw hxr
      have hinv := gen_invariant hf hR hxw hxr
      rcases irreducible_C ρ hirr (gen f R x) (fun g hg y hy =>
          mem_of_lie_invariant' hπ _ (fun Z y hy => hinv Z y hy) g hg y hy) with h | h
      · exfalso
        have := word_mem (R := R) (f := f) x (l := []) (by simp [Lowering])
        rw [h, Submodule.mem_bot] at this
        exact hx0 this
      · exact h
    have hHx := diagonal_apply_of_weight (f := f) hxw
    have hHy := diagonal_apply_of_weight (f := f) hyw
    have hyx : toVec v' ∈ gen f R (toVec v) := (htop _ _ hx0 hxw hxr).symm ▸ Submodule.mem_top
    have hxy : toVec v ∈ gen f R (toVec v') := (htop _ _ hy0 hyw hyr).symm ▸ Submodule.mem_top
    obtain ⟨s, hs⟩ := eigenvalue_of_mem_gen hR hxw _ hyx hy0 _ hHy
    obtain ⟨s', hs'⟩ := eigenvalue_of_mem_gen hR hyw _ hxy hx0 _ hHx
    have hs0 : (s : ℂ) = 0 := by
      have h1 : ((s + s' : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hs - hs'
      have h2 : s + s' = 0 := by exact_mod_cast h1
      have h3 : s = 0 := by omega
      simp [h3]
    obtain ⟨c, hc⟩ := eq_smul_of_mem_gen' hR hxw _ hyx (by rw [hHy, hs, hs0, add_zero])
    refine ⟨(complexEquiv N).symm c, ?_⟩
    apply toVec_injective
    rw [← hc]
    funext j
    have hmul : ∀ a b : N.C, TheoryLayer.Numbers.Arithmetic.mul a b = a * b := fun _ _ => rfl
    simp only [toVec, Pi.smul_apply, smul_eq_mul, hmul, map_mul, RingEquiv.apply_symm_apply]
  · -- dominance
    rintro w ⟨v, hv⟩
    obtain ⟨hv0, hw, hr⟩ := hdata w v hv
    intro i j hij
    have hfij := hltf i j hij
    have hne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hfij
    have hXY : R (E i j) * R (E j i) - R (E j i) * R (E i j) = R (E i i) - R (E j j) := by
      rw [← hR]
      simp only [E_mul_E, ↓reduceIte, map_sub]
    have hHY : (R (E i i) - R (E j j)) * R (E j i) - R (E j i) * (R (E i i) - R (E j j)) =
        -(2 : ℂ) • R (E j i) := by
      have h1 := hR (E i i) (E j i)
      have h2 := hR (E j j) (E j i)
      simp only [E_mul_E, hne, ↓reduceIte, zero_sub, sub_zero, map_neg] at h1 h2
      rw [sub_mul, mul_sub]
      have : (R (E i i) * R (E j i) - R (E j i) * R (E i i)) - (R (E j j) * R (E j i) - R (E j i) * R (E j j)) =
          -(2 : ℂ) • R (E j i) := by
        rw [← h1, ← h2]
        module
      rw [← this]
      abel
    obtain ⟨k, hk⟩ := sl2_nat (R (E i j)) (R (E j i)) (R (E i i) - R (E j j)) hXY hHY (toVec v) hv0 _
      (by rw [LinearMap.sub_apply, hw, hw, sub_smul]) (hr i j hfij)
    have h2 : ((intEquiv N.Z (w i) - intEquiv N.Z (w j) : ℤ) : ℂ) = ((k : ℤ) : ℂ) := by
      push_cast
      exact hk
    have h3 : intEquiv N.Z (w i) - intEquiv N.Z (w j) = k := by exact_mod_cast h2
    exact (map_le_map_iff (intEquiv N.Z)).1 (by omega)

end TheoryLayer.Proofs.HighestWeight
