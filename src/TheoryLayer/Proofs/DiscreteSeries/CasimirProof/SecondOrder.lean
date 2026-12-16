import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge
import TheoryLayer.Proofs.DiscreteSeries.CasimirProof.Calculus

/-!
# Second-order expressions in the noncompact derivatives of a covariant function on `U(p,q)`

Untrusted proof code. Notation: `G = U(p,q)`; `A`, `B` are representations of `U(p)`, `U(q)` of the book on `ℂ^JA`,
`ℂ^JB`; `F : G → A ⊗ B` is a smooth function, `F̂` is `F` with values in Mathlib's complex numbers (`hat`), and
`R_Z F` is the complexified right derivative (`rd`). `E_{i j̄}` (`eUp`) and `E_{j̄ i}` (`eDown`) are the elementary
matrices with one index `i` in the first block and one index `j̄ = p + j` in the second block. For endomorphisms `S`
of `ℂ^JA` and `T` of `ℂ^JB`, `S ⊗ T` (`ten S T`, bilinear) is the tensor product of their matrices, acting on the
vectors indexed by the pairs of the book.

For a matrix `X` over `End(ℂ^JA)` indexed by the rows of `U(p)` and a matrix `Y` over `End(ℂ^JB)` indexed by the rows
of `U(q)`, two functions `G → ℂ^(JA × JB)`, bilinear in `(X, Y)`:

* `Nplus X Y F = Σ_{i,j,i',j'} (X i i' ⊗ Y j j') (R_{E_{i j̄}} R_{E_{j̄' i'}} F)^`;
* `Nminus X Y F = Σ_{i,j,i',j'} (X i i' ⊗ Y j j') (R_{E_{j̄ i}} R_{E_{i' j̄'}} F)^`.

Results:

* **The derivative tensors** (`Nplus_eq_zero_of_box`, `Nminus_eq_zero_of_box`). The entry `((α, i'), (β, j'))` of
  `H₊ F(g)` is `(R_{E_{j̄' i'}} F)(g)(α, β)`, so the entry `((α, i), (β, j))` of `box X Y (H₊ F(g))^` is the entry
  `(α, β)` of `Σ_{i',j'} (X i i' ⊗ Y j j') (R_{E_{j̄' i'}} F)^(g)`. If `box X Y (H₊ F(g))^ = 0` for all `g`, then, since
  constant matrices commute with derivatives, `Nplus X Y F = 0`. The same for `H₋` and `Nminus`.
* **Step 1, commuting the two derivatives** (`Nminus_eq_Nplus_transpose`). For a covariant `F`:
  `Nminus X Y F = Nplus Xᵀ Yᵀ F + Z(X, Y) F̂`, where
  `Z(X, Y) = tr(X 𝔸) ⊗ tr Y − tr X ⊗ tr(Y 𝔹ᵀ)` (`Zop`), `𝔸 = (dA(E_ik))`, `𝔹 = (dB(E_jl))`. Indeed
  `[E_{j̄ i}, E_{i' j̄'}] = δ_{ii'} E_{j̄ j̄'} − δ_{jj'} E_{i' i}` is block diagonal, and by infinitesimal covariance
  `(R_{[E_{j̄ i}, E_{i' j̄'}]} F)^ = (δ_{jj'} dA(E_{i'i}) ⊗ 1 − δ_{ii'} 1 ⊗ dB(E_{jj'})) F̂` (`hat_rd_bracket_down_up`).
* **`Z` is a scalar** (`Zop_scalar`) for `X = φ(𝔸)` and `Y = ψ(𝔹ᵀ)`, `φ, ψ ∈ ℂ[X]`, if `A` and `B` are irreducible
  with highest weights: the traces of polynomials in `𝔸`, `𝔹ᵀ` are scalars.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.CasimirProof

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Interval Pair)
open TheoryLayer.LieAlgebra (bracket)
open TheoryLayer.Representations (IsIrreducible)
open TheoryLayer.HighestWeight (Index Weight Un IsRepresentationOfUn HasHighestWeight elementary)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ IsCovariant IsHPlus IsHMinus)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup IsRealForm IsSmooth IsComplexRightDerivative
  complexRightDerivative)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_apply)
open TheoryLayer.Proofs.LieAlgebra (repMatrix isContRep_repMatrix dC dCLin dCLin_apply toMatrix_bracket)
open TheoryLayer.Proofs.FunctionsOnGroups (IsClosedMatrix)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open TheoryLayer.Proofs.DiscreteSeries.Infinitesimal
open TheoryLayer.Proofs.DiscreteSeries.PieriBridge
open Matrix Polynomial

set_option linter.unusedSectionVars false

/-! ## Mathlib: sums, tensor products of operators -/

/-- Exchanging two pairs of summation indices. -/
theorem sum4_swap {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M] (f : α → β → α → β → M) :
    ∑ i, ∑ j, ∑ i', ∑ j', f i j i' j' = ∑ i', ∑ j', ∑ i, ∑ j, f i j i' j' := by
  calc ∑ i, ∑ j, ∑ i', ∑ j', f i j i' j' = ∑ i, ∑ i', ∑ j, ∑ j', f i j i' j' :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i', ∑ i, ∑ j, ∑ j', f i j i' j' := Finset.sum_comm
    _ = ∑ i', ∑ i, ∑ j', ∑ j, f i j i' j' :=
        Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i', ∑ j', ∑ i, ∑ j, f i j i' j' := Finset.sum_congr rfl fun i' _ => Finset.sum_comm

/-- `(−M) ⊗ L = −(M ⊗ L)`. -/
theorem kronC_neg_left {A A' B B' : Type} (M : Matrix A A' ℂ) (L : Matrix B B' ℂ) : kronC (-M) L = -kronC M L := by
  ext x y
  simp [kronC]

section Ten

variable {JA JB : Type} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB] [Fintype (Pair JA JB)]
  [DecidableEq (Pair JA JB)]

/-- **`S ⊗ T`**: the tensor product of the matrices of an endomorphism `S` of `ℂ^JA` and an endomorphism `T` of
`ℂ^JB`, a matrix indexed by the pairs of the book; bilinear in `(S, T)`. -/
def ten : Module.End ℂ (JA → ℂ) →ₗ[ℂ] Module.End ℂ (JB → ℂ) →ₗ[ℂ] Matrix (Pair JA JB) (Pair JA JB) ℂ :=
  LinearMap.mk₂ ℂ (fun S T => kronC (LinearMap.toMatrix' S) (LinearMap.toMatrix' T))
    (fun S S' T => by rw [map_add, kronC_add_left]) (fun c S T => by rw [map_smul, kronC_smul_left])
    (fun S T T' => by rw [map_add, kronC_add_right]) (fun c S T => by rw [map_smul, kronC_smul_right])

theorem ten_apply (S : Module.End ℂ (JA → ℂ)) (T : Module.End ℂ (JB → ℂ)) :
    ten S T = kronC (LinearMap.toMatrix' S) (LinearMap.toMatrix' T) := rfl

theorem ten_mul (S S' : Module.End ℂ (JA → ℂ)) (T T' : Module.End ℂ (JB → ℂ)) :
    ten S T * ten S' T' = ten (S * S') (T * T') := by
  rw [ten_apply, ten_apply, ten_apply, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, kronC_mul]

theorem ten_one : ten (1 : Module.End ℂ (JA → ℂ)) (1 : Module.End ℂ (JB → ℂ)) = 1 := by
  rw [ten_apply, LinearMap.toMatrix'_one, LinearMap.toMatrix'_one, kronC_one]

/-- `(S ⊗ T) ((S' ⊗ T') v) = (S S' ⊗ T T') v`. -/
theorem ten_mulVec_ten_mulVec (S S' : Module.End ℂ (JA → ℂ)) (T T' : Module.End ℂ (JB → ℂ)) (v : Pair JA JB → ℂ) :
    ten S T *ᵥ (ten S' T' *ᵥ v) = ten (S * S') (T * T') *ᵥ v := by
  rw [Matrix.mulVec_mulVec, ten_mul]

/-- `(Σ_i S_i) ⊗ (Σ_j T_j)` applied to a vector. -/
theorem ten_sum_sum_mulVec {ι κ : Type} (s : Finset ι) (t : Finset κ) (S : ι → Module.End ℂ (JA → ℂ))
    (T : κ → Module.End ℂ (JB → ℂ)) (v : Pair JA JB → ℂ) :
    ten (∑ i ∈ s, S i) (∑ j ∈ t, T j) *ᵥ v = ∑ i ∈ s, ∑ j ∈ t, ten (S i) (T j) *ᵥ v := by
  simp only [map_sum, LinearMap.sum_apply, Matrix.sum_mulVec]
  exact Finset.sum_comm

end Ten

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hp : 0 < p) (hq : 0 < q)
  {JA JB : Type} [TheoryLayer.Sets.Finite JA] [TheoryLayer.Sets.Finite JB]

/-! ## The generators and the noncompact elementary matrices -/

/-- `dA(E_ik) ⊗ 1`, as a tensor product of matrices. -/
theorem ten_gen_left (A : Un N p → JA → JA → N.C) (i k : Index N p) :
    ten (gen A i k) (1 : Module.End ℂ (JB → ℂ)) = kronC (dC (repMatrix A) (Matrix.single i k 1)) 1 := by
  rw [ten_apply, LinearMap.toMatrix'_one, gen, LinearMap.toMatrix'_toLin']

/-- `1 ⊗ dB(E_jl)`, as a tensor product of matrices. -/
theorem ten_gen_right (B : Un N q → JB → JB → N.C) (j l : Index N q) :
    ten (1 : Module.End ℂ (JA → ℂ)) (gen B j l) = kronC 1 (dC (repMatrix B) (Matrix.single j l 1)) := by
  rw [ten_apply, LinearMap.toMatrix'_one, gen, LinearMap.toMatrix'_toLin']

/-- **The matrix `E_{i j̄}`**, `i` in the first block and `j̄ = p + j` in the second block. -/
def eUp (i : Index N p) (j : Index N q) : Idx N p q → Idx N p q → N.C :=
  elementary (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inr j))

/-- **The matrix `E_{j̄ i}`**, `j̄ = p + j` in the second block and `i` in the first block. -/
def eDown (j : Index N q) (i : Index N p) : Idx N p q → Idx N p q → N.C :=
  elementary (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inl i))

theorem toMatrix_eUp (i : Index N p) (j : Index N q) :
    toMatrix N (eUp hp hq i j) = Matrix.single (emb hp hq (Sum.inl i)) (emb hp hq (Sum.inr j)) 1 :=
  TheoryLayer.Proofs.HighestWeight.toMatrix_elementary _ _

theorem toMatrix_eDown (j : Index N q) (i : Index N p) :
    toMatrix N (eDown hp hq j i) = Matrix.single (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inl i)) 1 :=
  TheoryLayer.Proofs.HighestWeight.toMatrix_elementary _ _

/-- `[E_{j̄ i}, E_{i' j̄'}] = δ_{ii'} E_{j̄ j̄'} − δ_{jj'} E_{i' i}`. -/
theorem toMatrix_bracket_down_up (i i' : Index N p) (j j' : Index N q) :
    toMatrix N (bracket (eDown hp hq j i) (eUp hp hq i' j')) =
      (if i = i' then Matrix.single (emb hp hq (Sum.inr j)) (emb hp hq (Sum.inr j')) (1 : ℂ) else 0) -
        (if j = j' then Matrix.single (emb hp hq (Sum.inl i')) (emb hp hq (Sum.inl i)) (1 : ℂ) else 0) := by
  rw [toMatrix_bracket, toMatrix_eDown, toMatrix_eUp]
  congr 1
  · split_ifs with h
    · subst h
      rw [Matrix.single_mul_single_same, mul_one]
    · exact Matrix.single_mul_single_of_ne _ _ _ _ (fun e => h (Sum.inl_injective ((emb hp hq).injective e))) _
  · split_ifs with h
    · subst h
      rw [Matrix.single_mul_single_same, mul_one]
    · exact Matrix.single_mul_single_of_ne _ _ _ _
        (fun e => h (Sum.inr_injective ((emb hp hq).injective e)).symm) _

/-! ## The second-order expressions -/

variable (hG : IsMatrixGroup (unitaryPQ N p q))

/-- **`Nplus X Y F = Σ_{i,j,i',j'} (X i i' ⊗ Y j j') (R_{E_{i j̄}} R_{E_{j̄' i'}} F)^`**, bilinear in `(X, Y)`. -/
def Nplus (F : Elem (unitaryPQ N p q) → Pair JA JB → N.C) :
    Matrix (Index N p) (Index N p) (Module.End ℂ (JA → ℂ)) →ₗ[ℂ]
      Matrix (Index N q) (Index N q) (Module.End ℂ (JB → ℂ)) →ₗ[ℂ] (Elem (unitaryPQ N p q) → Pair JA JB → ℂ) :=
  LinearMap.mk₂ ℂ (fun X Y g => ∑ i, ∑ j, ∑ i', ∑ j', ten (X i i') (Y j j') *ᵥ
      hat (rd hG (eUp hp hq i j) (rd hG (eDown hp hq j' i') F)) g)
    (fun X X' Y => by
      funext g
      simp only [Matrix.add_apply, map_add, LinearMap.add_apply, Matrix.add_mulVec, Finset.sum_add_distrib,
        Pi.add_apply])
    (fun c X Y => by
      funext g
      simp only [Matrix.smul_apply, map_smul, LinearMap.smul_apply, Matrix.smul_mulVec, Finset.smul_sum,
        Pi.smul_apply])
    (fun X Y Y' => by
      funext g
      simp only [Matrix.add_apply, map_add, Matrix.add_mulVec, Finset.sum_add_distrib, Pi.add_apply])
    (fun c X Y => by
      funext g
      simp only [Matrix.smul_apply, map_smul, Matrix.smul_mulVec, Finset.smul_sum, Pi.smul_apply])

/-- **`Nminus X Y F = Σ_{i,j,i',j'} (X i i' ⊗ Y j j') (R_{E_{j̄ i}} R_{E_{i' j̄'}} F)^`**, bilinear in `(X, Y)`. -/
def Nminus (F : Elem (unitaryPQ N p q) → Pair JA JB → N.C) :
    Matrix (Index N p) (Index N p) (Module.End ℂ (JA → ℂ)) →ₗ[ℂ]
      Matrix (Index N q) (Index N q) (Module.End ℂ (JB → ℂ)) →ₗ[ℂ] (Elem (unitaryPQ N p q) → Pair JA JB → ℂ) :=
  LinearMap.mk₂ ℂ (fun X Y g => ∑ i, ∑ j, ∑ i', ∑ j', ten (X i i') (Y j j') *ᵥ
      hat (rd hG (eDown hp hq j i) (rd hG (eUp hp hq i' j') F)) g)
    (fun X X' Y => by
      funext g
      simp only [Matrix.add_apply, map_add, LinearMap.add_apply, Matrix.add_mulVec, Finset.sum_add_distrib,
        Pi.add_apply])
    (fun c X Y => by
      funext g
      simp only [Matrix.smul_apply, map_smul, LinearMap.smul_apply, Matrix.smul_mulVec, Finset.smul_sum,
        Pi.smul_apply])
    (fun X Y Y' => by
      funext g
      simp only [Matrix.add_apply, map_add, Matrix.add_mulVec, Finset.sum_add_distrib, Pi.add_apply])
    (fun c X Y => by
      funext g
      simp only [Matrix.smul_apply, map_smul, Matrix.smul_mulVec, Finset.smul_sum, Pi.smul_apply])

variable {F : Elem (unitaryPQ N p q) → Pair JA JB → N.C}
  (X : Matrix (Index N p) (Index N p) (Module.End ℂ (JA → ℂ)))
  (Y : Matrix (Index N q) (Index N q) (Module.End ℂ (JB → ℂ)))

theorem Nplus_apply (g : Elem (unitaryPQ N p q)) :
    Nplus hp hq hG F X Y g = ∑ i, ∑ j, ∑ i', ∑ j', ten (X i i') (Y j j') *ᵥ
      hat (rd hG (eUp hp hq i j) (rd hG (eDown hp hq j' i') F)) g := rfl

theorem Nminus_apply (g : Elem (unitaryPQ N p q)) :
    Nminus hp hq hG F X Y g = ∑ i, ∑ j, ∑ i', ∑ j', ten (X i i') (Y j j') *ᵥ
      hat (rd hG (eDown hp hq j i) (rd hG (eUp hp hq i' j') F)) g := rfl

/-! ## The derivative tensors -/

variable (hc : IsClosedMatrix (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))

include hc hR in
/-- **If `box X Y (H₊ F(g))^ = 0` for all `g`, then `Nplus X Y F = 0`.** -/
theorem Nplus_eq_zero_of_box (hF : IsSmooth hG F)
    (h : ∀ (g : Elem (unitaryPQ N p q)) (H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C),
      IsHPlus hG hc hR F hF g H → box X Y (fun x => complexHom N (H x)) = 0) : Nplus hp hq hG F X Y = 0 := by
  funext g
  rw [Nplus_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have key : ∀ g', ∑ k : Index N p × Index N q,
      ten (X i k.1) (Y j k.2) *ᵥ hat (rd hG (eDown hp hq k.2 k.1) F) g' = 0 := by
    intro g'
    have hH : IsHPlus hG hc hR F hF g' (fun x => rd hG (eDown hp hq x.snd.snd x.fst.snd) F g'
        ⟨x.fst.fst, x.snd.fst⟩) := by
      intro i' j' r s α β hr hs
      have er : r = emb hp hq (Sum.inr j') := Elem.ext' hr
      have es : s = emb hp hq (Sum.inl i') := Elem.ext' hs
      subst er es
      rw [crd_eq_rd hG hc hR hF]
      rfl
    have h0 := h g' _ hH
    funext x
    have h1 := congrFun h0 ⟨⟨x.fst, i⟩, ⟨x.snd, j⟩⟩
    rw [box_apply] at h1
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply]
    exact h1
  have h2 := rd_linear hG hc hR (F := fun k : Index N p × Index N q => rd hG (eDown hp hq k.2 k.1) F)
    (fun k => isSmooth_rd hG hc hR hF _) (eUp hp hq i j) (fun k => ten (X i k.1) (Y j k.2)) key g
  rw [Fintype.sum_prod_type] at h2
  exact h2

include hc hR in
/-- **If `box X Y (H₋ F(g))^ = 0` for all `g`, then `Nminus X Y F = 0`.** -/
theorem Nminus_eq_zero_of_box (hF : IsSmooth hG F)
    (h : ∀ (g : Elem (unitaryPQ N p q)) (H : Pair (Pair JA (Index N p)) (Pair JB (Index N q)) → N.C),
      IsHMinus hG hc hR F hF g H → box X Y (fun x => complexHom N (H x)) = 0) : Nminus hp hq hG F X Y = 0 := by
  funext g
  rw [Nminus_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have key : ∀ g', ∑ k : Index N p × Index N q,
      ten (X i k.1) (Y j k.2) *ᵥ hat (rd hG (eUp hp hq k.1 k.2) F) g' = 0 := by
    intro g'
    have hH : IsHMinus hG hc hR F hF g' (fun x => rd hG (eUp hp hq x.fst.snd x.snd.snd) F g'
        ⟨x.fst.fst, x.snd.fst⟩) := by
      intro i' j' r s α β hr hs
      have er : r = emb hp hq (Sum.inl i') := Elem.ext' hr
      have es : s = emb hp hq (Sum.inr j') := Elem.ext' hs
      subst er es
      rw [crd_eq_rd hG hc hR hF]
      rfl
    have h0 := h g' _ hH
    funext x
    have h1 := congrFun h0 ⟨⟨x.fst, i⟩, ⟨x.snd, j⟩⟩
    rw [box_apply] at h1
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply]
    exact h1
  have h2 := rd_linear hG hc hR (F := fun k : Index N p × Index N q => rd hG (eUp hp hq k.1 k.2) F)
    (fun k => isSmooth_rd hG hc hR hF _) (eDown hp hq j i) (fun k => ten (X i k.1) (Y j k.2)) key g
  rw [Fintype.sum_prod_type] at h2
  exact h2

/-! ## Step 1: commuting the two derivatives -/

variable {A : Un N p → JA → JA → N.C} {B : Un N q → JB → JB → N.C} (hA : IsRepresentationOfUn A)
  (hB : IsRepresentationOfUn B)

include hA hB hR in
/-- **The derivative along the commutator** `[E_{j̄ i}, E_{i' j̄'}] = δ_{ii'} E_{j̄ j̄'} − δ_{jj'} E_{i' i}` of a
covariant function: `(δ_{jj'} dA(E_{i'i}) ⊗ 1 − δ_{ii'} 1 ⊗ dB(E_{jj'})) F̂`. -/
theorem hat_rd_bracket_down_up (hcov : IsCovariant A B F) (hF : IsSmooth hG F) (i i' : Index N p)
    (j j' : Index N q) (g : Elem (unitaryPQ N p q)) :
    hat (rd hG (bracket (eDown hp hq j i) (eUp hp hq i' j')) F) g =
      (if j = j' then ten (gen A i' i) (1 : Module.End ℂ (JB → ℂ)) else 0) *ᵥ hat F g -
        (if i = i' then ten (1 : Module.End ℂ (JA → ℂ)) (gen B j j') else 0) *ᵥ hat F g := by
  have hM := toMatrix_bracket_down_up hp hq i i' j j'
  have hbd : IsBlockDiag (emb hp hq) (toMatrix N (bracket (eDown hp hq j i) (eUp hp hq i' j'))) := by
    rw [hM]
    intro x y
    constructor <;> split_ifs <;> simp
  have h := complexRightDerivative_blockDiag hp hq A B hA hB hG hcov hbd (rd_spec hG hR hF _) g
  have e1 : blk₁ (emb hp hq) (toMatrix N (bracket (eDown hp hq j i) (eUp hp hq i' j'))) =
      -(if j = j' then Matrix.single i' i (1 : ℂ) else 0) := by
    rw [hM]
    ext x y
    split_ifs <;> simp [blk₁, Matrix.single_apply]
  have e2 : blk₂ (emb hp hq) (toMatrix N (bracket (eDown hp hq j i) (eUp hp hq i' j'))) =
      if i = i' then Matrix.single j j' (1 : ℂ) else 0 := by
    rw [hM]
    ext x y
    split_ifs <;> simp [blk₂, Matrix.single_apply]
  have e3 : dC (repMatrix A) (-(if j = j' then Matrix.single i' i (1 : ℂ) else 0)) =
      -(if j = j' then dC (repMatrix A) (Matrix.single i' i 1) else 0) := by
    rw [← dCLin_apply (isContRep_repMatrix A hA), map_neg, apply_ite (dCLin (isContRep_repMatrix A hA)), map_zero]
    rfl
  have e4 : dC (repMatrix B) (if i = i' then Matrix.single j j' (1 : ℂ) else 0) =
      if i = i' then dC (repMatrix B) (Matrix.single j j' 1) else 0 := by
    rw [← dCLin_apply (isContRep_repMatrix B hB), apply_ite (dCLin (isContRep_repMatrix B hB)), map_zero]
    rfl
  have e5 : kronC (-(if j = j' then dC (repMatrix A) (Matrix.single i' i 1) else 0)) (1 : Matrix JB JB ℂ) =
      -(if j = j' then ten (gen A i' i) (1 : Module.End ℂ (JB → ℂ)) else 0) := by
    rw [kronC_neg_left]
    congr 1
    split_ifs
    · rw [ten_gen_left]
    · exact kronC_zero_left _
  have e6 : kronC (1 : Matrix JA JA ℂ) (if i = i' then dC (repMatrix B) (Matrix.single j j' 1) else 0) =
      if i = i' then ten (1 : Module.End ℂ (JA → ℂ)) (gen B j j') else 0 := by
    split_ifs
    · rw [ten_gen_right]
    · exact kronC_zero_right _
  rw [e1, e2, e3, e4, e5, e6] at h
  refine h.trans ?_
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, neg_add, neg_neg, sub_eq_add_neg]
  rfl

/-- **`Z(X, Y) = tr(X 𝔸) ⊗ tr Y − tr X ⊗ tr(Y 𝔹ᵀ)`**, for `𝔸 = (dA(E_ik))` and `𝔹 = (dB(E_jl))`. -/
def Zop (A : Un N p → JA → JA → N.C) (B : Un N q → JB → JB → N.C)
    (X : Matrix (Index N p) (Index N p) (Module.End ℂ (JA → ℂ)))
    (Y : Matrix (Index N q) (Index N q) (Module.End ℂ (JB → ℂ))) : Matrix (Pair JA JB) (Pair JA JB) ℂ :=
  ten (trace (X * of (gen A))) (trace Y) - ten (trace X) (trace (Y * (of (gen B))ᵀ))

include hc hR hA hB in
/-- **Step 1: commuting the two derivatives.** For a smooth covariant `F`:
`Nminus X Y F = Nplus Xᵀ Yᵀ F + Z(X, Y) F̂`. -/
theorem Nminus_eq_Nplus_transpose (hcov : IsCovariant A B F) (hF : IsSmooth hG F) (g : Elem (unitaryPQ N p q)) :
    Nminus hp hq hG F X Y g = Nplus hp hq hG F Xᵀ Yᵀ g + Zop A B X Y *ᵥ hat F g := by
  have hbr : ∀ (i : Index N p) (j : Index N q) (i' : Index N p) (j' : Index N q),
      hat (rd hG (eDown hp hq j i) (rd hG (eUp hp hq i' j') F)) g =
        hat (rd hG (eUp hp hq i' j') (rd hG (eDown hp hq j i) F)) g +
          ((if j = j' then ten (gen A i' i) (1 : Module.End ℂ (JB → ℂ)) else 0) *ᵥ hat F g -
            (if i = i' then ten (1 : Module.End ℂ (JA → ℂ)) (gen B j j') else 0) *ᵥ hat F g) := by
    intro i j i' j'
    rw [← hat_rd_bracket_down_up hp hq hG hR hA hB hcov hF i i' j j' g, ← rd_bracket hG hc hR hF]
    abel
  rw [Nminus_apply, Nplus_apply]
  simp only [hbr, Matrix.mulVec_add, Matrix.mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · rw [sum4_swap]
    rfl
  · rw [Zop, Matrix.sub_mulVec]
    congr 1
    · have e : ∀ (i : Index N p) (j : Index N q) (i' : Index N p) (j' : Index N q),
          ten (X i i') (Y j j') *ᵥ ((if j = j' then ten (gen A i' i) (1 : Module.End ℂ (JB → ℂ)) else 0) *ᵥ
            hat F g) = if j = j' then ten (X i i' * gen A i' i) (Y j j') *ᵥ hat F g else 0 := by
        intro i j i' j'
        split_ifs
        · rw [ten_mulVec_ten_mulVec, mul_one]
        · rw [Matrix.zero_mulVec, Matrix.mulVec_zero]
      simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.of_apply]
      rw [ten_sum_sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, LinearMap.sum_apply, Matrix.sum_mulVec]
    · have e : ∀ (i : Index N p) (j : Index N q) (i' : Index N p),
          ∑ j', ten (X i i') (Y j j') *ᵥ ((if i = i' then ten (1 : Module.End ℂ (JA → ℂ)) (gen B j j') else 0) *ᵥ
            hat F g) = if i = i' then ∑ j', ten (X i i') (Y j j' * gen B j j') *ᵥ hat F g else 0 := by
        intro i j i'
        split_ifs
        · refine Finset.sum_congr rfl fun j' _ => ?_
          rw [ten_mulVec_ten_mulVec, mul_one]
        · simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, Finset.sum_const_zero]
      simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [ten_sum_sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, Matrix.sum_mulVec]

/-- **`Z(X, Y)` is a scalar** for `X = φ(𝔸)` and `Y = ψ(𝔹ᵀ)`, if `A` and `B` are irreducible with highest weights:
the traces of polynomials in `𝔸` and in `𝔹ᵀ` are scalars. -/
theorem Zop_scalar (hAi : IsIrreducible N A) {a : Weight N p} (hAw : HasHighestWeight A hA a)
    (hBi : IsIrreducible N B) {b : Weight N q} (hBw : HasHighestWeight B hB b) (φ ψ : ℂ[X]) :
    ∃ ζ : ℂ, Zop A B (aeval (of (gen A)) φ) (aeval (of (gen B))ᵀ ψ) =
      ζ • (1 : Matrix (Pair JA JB) (Pair JA JB) ℂ) := by
  obtain ⟨c₁, h₁⟩ := gen_trace_aeval_scalar hA hAi hAw (φ * Polynomial.X)
  obtain ⟨c₂, h₂⟩ := gen_trace_aeval_transpose_scalar hB hBi hBw ψ
  obtain ⟨c₃, h₃⟩ := gen_trace_aeval_scalar hA hAi hAw φ
  obtain ⟨c₄, h₄⟩ := gen_trace_aeval_transpose_scalar hB hBi hBw (ψ * Polynomial.X)
  rw [map_mul, aeval_X] at h₁ h₄
  refine ⟨c₂ * c₁ - c₄ * c₃, ?_⟩
  rw [Zop, h₁, h₂, h₃, h₄]
  simp only [map_smul, LinearMap.smul_apply, ten_one, smul_smul, sub_smul]

end TheoryLayer.Proofs.DiscreteSeries.CasimirProof
