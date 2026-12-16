import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Books.HighestWeight

/-!
# Book: the discrete series of `U(p,q)`, by first-order equations

This book builds on the earlier books and imports nothing else. **It assumes the claims of the books `Sets`,
`FunctionsOnGroups` and `HighestWeight`.**

Here `p, q ≥ 0` are integers of a number system `N` with `n = p + q ≥ 1`, the index set `{1, …, n}` is split into the
first block `{1, …, p}` and the second block `{p + 1, …, n}`, and `J = diag(1, …, 1, −1, …, −1)`.

* **The group** `G = U(p,q)`: the complex matrices `g` with `g* J g = J`. **The subgroup** `K = U(p) × U(q)`: its
  elements which are block diagonal, with blocks `k_p ∈ U(p)` and `k_q ∈ U(q)`.
* **Discrete series pairs.** For dominant weights `a` of `U(p)` and `b` of `U(q)` put `x_i = a_i + p + 1 − 2i` and
  `y_j = b_j + q + 1 − 2j`. `(a | b)` is a discrete series pair if `|x_i − y_j| ≥ 2` for all `i`, `j` (the gap
  condition with gap `2`). Sorting the `x_i`, `y_j` recovers the Harish-Chandra parameter `λ`, with its signs.
* **Schmid's equations.** `A` and `B` are irreducible representations of `U(p)` and `U(q)` with highest weights `a`
  and `b`. A function `f : G → A ⊗ B` is **covariant** if `f(g k) = (A(k_p)⁻¹ ⊗ B(k_q)⁻¹) f(g)` for `k` in `K`. With
  `j̄ = p + j` and `R_{rs}` the right derivative at the matrix `E_{rs}`, the derivative tensors are
  `H₊ f(g) = Σ R_{j̄ i} f(g) ⊗ E_{i j̄}` and `H₋ f(g) = Σ R_{i j̄} f(g) ⊗ E_{j̄ i}`. For `x_i < y_j`, every
  `K`-intertwiner from `(A ⊗ V_p) ⊗ (B ⊗ V_q*)` to an irreducible `C ⊗ D` with highest weights `(a + e_i | b − e_j)`
  sends `H₊ f(g)` to `0`; for `x_i > y_j`, the same for `H₋ f(g)` and `(a − e_i | b + e_j)`. These first-order
  equations are local: on every open subset of `G` their smooth covariant solutions form a sheaf, a generalization
  of the Cauchy–Riemann equations (for `U(1,1)` they say that a function on the disc is holomorphic, or
  antiholomorphic, after division by a fixed factor). The claims are about its global sections: **smooth solutions**,
  **bounded** ones and **square-integrable** ones (called simply solutions). Bounded does not imply square integrable:
  already for `U(1,1)` there are bounded solutions which are not square integrable.
* **The kernel**: `F : G → End(A ⊗ B)` with `F(1) = 1`, square-integrable solutions as columns, and
  `F(k g) = F(g) (A(k_p) ⊗ B(k_q))⁻¹`; for the discrete series `π` and an isometric embedding `ι` of `A ⊗ B` as its
  lowest `K`-type, `F(g) = ι* π(g)⁻¹ ι`. **The type kernel**: `e(g) = d ⟨F(g) v, v⟩` for a unit product `v` of highest
  weight vectors, where `d` is the formal degree, `1/d = ∫ |⟨v, F(g) v⟩|²`.

The first claims say that `U(p,q)` is a closed group of matrices and a real form.

**The claims**, for every discrete series pair:
* the solutions form a vector space on which `G` acts by left translation;
* **realization**: there is a non-zero square-integrable solution; the square-integrable solutions are irreducible
  under left translation; the lowest `K`-type `A ⊗ B` occurs once (there is exactly one kernel); every `K`-type has
  highest weight `(a | b)` plus a sum of positive roots;

and, for integrable discrete series, those with `|x_i − y_j| ≥ n + 1` for all `i`, `j`:
* **bounded solutions with two compact types**: they form a finite-dimensional space, their order of vanishing at `1`
  is bounded by the Casimir values of the two types, and for the lowest type they are multiples of the kernel;
* **reproducing a bounded solution**: `∫ e(g) ⟨v, F(x g)⟩ dg = ⟨v, F(x)⟩`;
* **cuspidality**: the type kernel is integrable and its integrals over the unipotent radical of every proper
  parabolic subgroup vanish;

and **weighted decay**: if the opposite-sign gaps of `λ` are at least `β + n⁵`, every `K`-finite matrix coefficient `c`
has `sup |c(u)| ‖u‖_op^β < ∞` and `∫ |c(u)| ‖u‖_op^{β + 1} du < ∞`.

**Not stated here.** The classification of the discrete series as abstract unitary representations (Harish-Chandra),
their analytic realization (Yamashita), Miličić's decay estimate in the positive chamber, the type projection in an
arbitrary unitary representation and the real analyticity of bounded solutions. These need unitary representations on
Hilbert spaces, restricted roots or real analytic functions, which the books do not have yet. The claims above are the
consequences of these results which are stated for the solutions.
-/

namespace TheoryLayer.DiscreteSeries

open TheoryLayer.Logic
open TheoryLayer.Numbers
open TheoryLayer.Sets
open TheoryLayer.Fields
open TheoryLayer.LinearAlgebra
open TheoryLayer.Topology
open TheoryLayer.UnitaryGroup
open TheoryLayer.Representations
open TheoryLayer.LieAlgebra
open TheoryLayer.HighestWeight
open TheoryLayer.FunctionsOnGroups

/-! **The assumptions of this book**: the claims of the books `Sets`, `FunctionsOnGroups` and `HighestWeight`
hold. -/
section

variable [sets : Sets.Claims] [FunctionsOnGroups.Claims] [HighestWeight.Claims]

/-- The pairs of elements of two finite sets form a finite set. -/
noncomputable instance {A B : Type} [a : Finite A] [b : Finite B] : Finite (Pair A B) :=
  ⟨sets.pairFinite A B a.isFinite b.isFinite⟩

/-! # Part 1: the group `U(p,q)` -/

section

variable (N : NumberSystem) (p q : N.Z) [Finite (Index N (p + q))]

/-- The index set `{1, …, p + q}`. -/
noncomputable abbrev Idx : Type := Index N (p + q)

/-- The matrix `J = diag(1, …, 1, −1, …, −1)`, with `p` entries `1`. -/
noncomputable def signMatrix : Matrix N.C (Idx N p q) (Idx N p q) :=
  fun r s => if r = s then (if r.val ≤ p then 1 else -1) else 0

/-- **The group `U(p,q)`**: the matrices `g` with `g* J g = J`. -/
noncomputable def unitaryPQ : Subset (Matrix N.C (Idx N p q) (Idx N p q)) :=
  fun g => product (adjoint g) (product (signMatrix N p q) g) = signMatrix N p q

/-- **The subgroup `K`**: the elements of `U(p,q)` whose entries `g r s` vanish when one of `r`, `s` lies in the
first block and the other in the second. -/
noncomputable def maxCompact : Subset (Matrix N.C (Idx N p q) (Idx N p q)) :=
  fun g => g ∈ unitaryPQ N p q ∧ ∀ r s : Idx N p q, (r.val ≤ p ∧ ¬ s.val ≤ p) ∨ (¬ r.val ≤ p ∧ s.val ≤ p) → g r s = 0

end

/-- `U(p,q)` is a closed group of matrices and a real form. -/
noncomputable def UnitaryPQIsRealForm : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N (p + q))],
    IsMatrixGroup (unitaryPQ N p q) ∧ IsRealForm (unitaryPQ N p q) ∧ IsClosedSet (unitaryPQ N p q)

end

/-- **The first claims of this book.** They include the claims of the books it assumes. -/
class Claims1 : Prop extends sets : Sets.Claims, functionsOnGroups : FunctionsOnGroups.Claims,
    highestWeight : HighestWeight.Claims where
  unitaryPQIsRealForm : UnitaryPQIsRealForm

/-! # Part 2: the equations

From here on the first claims are assumed. -/

section

variable [TheoryLayer.DiscreteSeries.Claims1]

section

variable {N : NumberSystem} {p q : N.Z} [Finite (Index N (p + q))]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  [Finite (Index N p)] [Finite (Index N q)] {JA JB : Type} [Finite JA] [Finite JB]

/-! The facts `hG`, `hc` and `hR` that `U(p,q)` is a closed group of matrices and a real form are parameters of the definitions
below; the first claims say that they hold. -/

/-! ## Blocks, tensor products, covariance -/

/-- **`kp` is the upper left block of `k`**: `kp i i' = k r r'` whenever `r = i` and `r' = i'` in the first block. -/
noncomputable def IsUpperBlock (k : Matrix N.C (Idx N p q) (Idx N p q))
    (kp : Matrix N.C (Index N p) (Index N p)) : Prop :=
  ∀ (i i' : Index N p) (r r' : Idx N p q), r.val = i.val → r'.val = i'.val → kp i i' = k r r'

/-- **`kq` is the lower right block of `k`**: `kq j j' = k r r'` whenever `r = p + j` and `r' = p + j'`. -/
noncomputable def IsLowerBlock (k : Matrix N.C (Idx N p q) (Idx N p q))
    (kq : Matrix N.C (Index N q) (Index N q)) : Prop :=
  ∀ (j j' : Index N q) (r r' : Idx N p q), r.val = p + j.val → r'.val = p + j'.val → kq j j' = k r r'

/-- **The tensor product** `M ⊗ M'` of two matrices (the Kronecker product), with rows and columns indexed by
pairs. -/
noncomputable def kron {A A' B B' : Type} (M : A → A' → N.C) (M' : B → B' → N.C) : Pair A B → Pair A' B' → N.C :=
  fun x y => M x.fst y.fst * M' x.snd y.snd

/-- The matrix whose entries are the complex conjugates of those of `M`. For a unitary matrix this is the dual
representation: `(M⁻¹)ᵀ`. -/
noncomputable def conjMatrix {A B : Type} (M : A → B → N.C) : A → B → N.C := fun a b => conj (M a b)

/-- **`f` is covariant**: `f(g k) = (A(k_p)⁻¹ ⊗ B(k_q)⁻¹) f(g)` for every `k` in `K`, written as
`(A(k_p) ⊗ B(k_q)) f(g k) = f(g)`. -/
noncomputable def IsCovariant (A : Un N p → Matrix N.C JA JA) (B : Un N q → Matrix N.C JB JB)
    (f : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)) : Prop :=
  ∀ (g gk : Elem (unitaryPQ N p q)) (k : Elem (maxCompact N p q)) (kp : Un N p) (kq : Un N q),
    gk.val = product g.val k.val → IsUpperBlock k.val kp.val → IsLowerBlock k.val kq.val →
    apply (kron (A kp) (B kq)) (f gk) = f g

/-! ## The derivative tensors -/

/-- **`H = H₊ f(g)`**: its entry at `((α, i), (β, j))` is the entry `(α, β)` of `R_{j̄ i} f(g)`, the right derivative
of `f` at the matrix `E_{j̄ i}`, where `j̄ = p + j`. -/
noncomputable def IsHPlus (f : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)) (hf : IsSmooth hG f)
    (g : Elem (unitaryPQ N p q)) (H : Vec N.C (Pair (Pair JA (Index N p)) (Pair JB (Index N q)))) : Prop :=
  ∀ (i : Index N p) (j : Index N q) (r s : Idx N p q) (α : JA) (β : JB), r.val = p + j.val → s.val = i.val →
    H ⟨⟨α, i⟩, ⟨β, j⟩⟩ = complexRightDerivative hG hc hR f hf (elementary r s) g ⟨α, β⟩

/-- **`H = H₋ f(g)`**: its entry at `((α, i), (β, j))` is the entry `(α, β)` of `R_{i j̄} f(g)`. -/
noncomputable def IsHMinus (f : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)) (hf : IsSmooth hG f)
    (g : Elem (unitaryPQ N p q)) (H : Vec N.C (Pair (Pair JA (Index N p)) (Pair JB (Index N q)))) : Prop :=
  ∀ (i : Index N p) (j : Index N q) (r s : Idx N p q) (α : JA) (β : JB), r.val = i.val → s.val = p + j.val →
    H ⟨⟨α, i⟩, ⟨β, j⟩⟩ = complexRightDerivative hG hc hR f hf (elementary r s) g ⟨α, β⟩

/-- The action of `(k_p, k_q)` on `(A ⊗ V_p) ⊗ (B ⊗ V_q*)`, the space of `H₊ f(g)`. -/
noncomputable def plusAction (A : Un N p → Matrix N.C JA JA) (B : Un N q → Matrix N.C JB JB) (kp : Un N p)
    (kq : Un N q) :
    Matrix N.C (Pair (Pair JA (Index N p)) (Pair JB (Index N q))) (Pair (Pair JA (Index N p)) (Pair JB (Index N q))) :=
  kron (kron (A kp) kp.val) (kron (B kq) (conjMatrix kq.val))

/-- The action of `(k_p, k_q)` on `(A ⊗ V_p*) ⊗ (B ⊗ V_q)`, the space of `H₋ f(g)`. -/
noncomputable def minusAction (A : Un N p → Matrix N.C JA JA) (B : Un N q → Matrix N.C JB JB) (kp : Un N p)
    (kq : Un N q) :
    Matrix N.C (Pair (Pair JA (Index N p)) (Pair JB (Index N q))) (Pair (Pair JA (Index N p)) (Pair JB (Index N q))) :=
  kron (kron (A kp) (conjMatrix kp.val)) (kron (B kq) kq.val)

/-! ## The gap condition and the equations -/

/-- `x_i = a_i + p + 1 − 2i`. -/
noncomputable def rowX (a : Weight N p) (i : Index N p) : N.Z := a i + p + 1 - (i.val + i.val)

/-- `y_j = b_j + q + 1 − 2j`. -/
noncomputable def rowY (b : Weight N q) (j : Index N q) : N.Z := b j + q + 1 - (j.val + j.val)

/-- **The gap condition with gap `g`**: every `x_i` and every `y_j` differ by at least `g`. -/
noncomputable def HasGap (g : N.Z) (a : Weight N p) (b : Weight N q) : Prop :=
  ∀ i j, rowX a i + g ≤ rowY b j ∨ rowY b j + g ≤ rowX a i

/-- The weight `a + e_i`. -/
noncomputable def raise {n : N.Z} (a : Weight N n) (i : Index N n) : Weight N n :=
  fun i' => if i' = i then a i' + 1 else a i'

/-- The weight `a − e_i`. -/
noncomputable def lower {n : N.Z} (a : Weight N n) (i : Index N n) : Weight N n :=
  fun i' => if i' = i then a i' - 1 else a i'

/-- **The equations.** For every `g` in `U(p,q)`:
* if `x_i < y_j`, then for all irreducible representations `C` of `U(p)` and `D` of `U(q)` with highest weights
  `a + e_i` and `b − e_j`, and every intertwiner `φ` from `(A ⊗ V_p) ⊗ (B ⊗ V_q*)` to `C ⊗ D`, `φ (H₊ f(g)) = 0`;
* if `x_i > y_j`, the same for `H₋ f(g)`, with highest weights `a − e_i` and `b + e_j`. -/
noncomputable def SatisfiesEquations (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB) (f : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB))
    (hf : IsSmooth hG f) : Prop :=
  ∀ g : Elem (unitaryPQ N p q),
    (∀ i j, rowX a i < rowY b j →
      ∀ (JC JD : Type) [Finite JC] [Finite JD] (C : Un N p → Matrix N.C JC JC) (D : Un N q → Matrix N.C JD JD)
        (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D),
        IsIrreducible N C → HasHighestWeight C hC (raise a i) →
        IsIrreducible N D → HasHighestWeight D hD (lower b j) →
        ∀ φ : Matrix N.C (Pair JC JD) (Pair (Pair JA (Index N p)) (Pair JB (Index N q))),
          (∀ kp kq, product φ (plusAction A B kp kq) = product (kron (C kp) (D kq)) φ) →
          ∃ H, IsHPlus hG hc hR f hf g H ∧ apply φ H = zero N) ∧
    (∀ i j, rowY b j < rowX a i →
      ∀ (JC JD : Type) [Finite JC] [Finite JD] (C : Un N p → Matrix N.C JC JC) (D : Un N q → Matrix N.C JD JD)
        (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D),
        IsIrreducible N C → HasHighestWeight C hC (lower a i) →
        IsIrreducible N D → HasHighestWeight D hD (raise b j) →
        ∀ φ : Matrix N.C (Pair JC JD) (Pair (Pair JA (Index N p)) (Pair JB (Index N q))),
          (∀ kp kq, product φ (minusAction A B kp kq) = product (kron (C kp) (D kq)) φ) →
          ∃ H, IsHMinus hG hc hR f hf g H ∧ apply φ H = zero N)


/-! ## Solutions -/

/-- **`f` is a solution**: `f : U(p,q) → A ⊗ B` is smooth, square integrable and covariant, and satisfies the
equations. -/
noncomputable def IsSolution (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB)
    (f : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)) : Prop :=
  ∃ hf : IsSmooth hG f, IsSquareIntegrable f ∧ IsCovariant A B f ∧ SatisfiesEquations hG hc hR a b A B f hf

/-! ## The kernel -/

/-- **`F` is the kernel**: `F` assigns to every `g` in `U(p,q)` a matrix acting on `A ⊗ B`, such that
* `F(1)` is the identity matrix;
* every column of `F` is a solution;
* `F` is covariant on the left: `F(k g) = F(g) (A(k_p)⁻¹ ⊗ B(k_q)⁻¹)` for `k` in `K`, written as
  `F(k g) (A(k_p) ⊗ B(k_q)) = F(g)`.

In terms of the discrete series `π` and an isometric embedding `ι` of `A ⊗ B` into `π` as its lowest `K`-type, the
kernel is `F(g) = ι* π(g)⁻¹ ι`. -/
noncomputable def IsKernel (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB)
    (F : Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JA JB)) : Prop :=
  (∀ g : Elem (unitaryPQ N p q), g.val = identity (Idx N p q) → F g = identity (Pair JA JB)) ∧
  (∀ e : Pair JA JB, IsSolution hG hc hR a b A B (fun g x => F g x e)) ∧
  ∀ (g kg : Elem (unitaryPQ N p q)) (k : Elem (maxCompact N p q)) (kp : Un N p) (kq : Un N q),
    kg.val = product k.val g.val → IsUpperBlock k.val kp.val → IsLowerBlock k.val kq.val →
    product (F kg) (kron (A kp) (B kq)) = F g

/-! ## Bounded solutions, finiteness under `K`, coefficients -/

/-- **`f` is a smooth solution**: `f : U(p,q) → A ⊗ B` is smooth and covariant, and satisfies the equations. These are
the global sections of the sheaf of solutions; no growth condition is imposed. -/
noncomputable def IsSmoothSolution (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB) (f : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)) : Prop :=
  ∃ hf : IsSmooth hG f, IsCovariant A B f ∧ SatisfiesEquations hG hc hR a b A B f hf

/-- **`f` is bounded**: there is a real `C` with `|f(g)_x|² ≤ C` for every `g` and every coordinate `x`. -/
noncomputable def IsBoundedFunction {J : Type} (f : Elem (unitaryPQ N p q) → Vec N.C J) : Prop :=
  ∃ C : N.R, ∀ g x, Complex.normSq (f g x) ≤ C

/-- The Hermitian product `⟨u, w⟩ = ∑ ū_x w_x`, conjugate linear in the first variable. -/
noncomputable def inner {J : Type} [Finite J] (u w : Vec N.C J) : N.C := ∑ x, conj (u x) * w x

/-- **`f` is `K`-finite on the left**: the functions `g ↦ f(k g)`, for `k` in `K`, lie in the span of finitely many
functions. -/
noncomputable def IsLeftKFinite {J : Type} (f : Elem (unitaryPQ N p q) → Vec N.C J) : Prop :=
  ∃ (R : Type) (_ : Finite R) (e : R → Elem (unitaryPQ N p q) → Vec N.C J),
    ∀ k : Elem (maxCompact N p q), ∃ c : R → N.C, ∀ (g kg : Elem (unitaryPQ N p q)),
      kg.val = product k.val g.val → ∀ x, f kg x = ∑ r, c r * e r g x

/-- **`u` is integrable** for the Haar integral `H`: it has an integral (which, by the definition of the integral,
means that `|u|` is integrable). -/
noncomputable def IsIntegrable (H : TestFunction N (unitaryPQ N p q) → N.R) (u : Elem (unitaryPQ N p q) → N.C) :
    Prop :=
  ∃ z, IsIntegral H u z

/-- **`c` is the matrix coefficient `x ↦ ⟨f, L(x) f'⟩`** of two square-integrable functions, for the left translation
`L(x) f'(y) = f'(x⁻¹ y)`: `c(x) = ∫ ⟨f(y), f'(x⁻¹ y)⟩ dy`. For solutions, these are the matrix coefficients of the
discrete series realized by the solutions, and the `K`-finite ones are those of left `K`-finite solutions. -/
noncomputable def IsCoefficient (H : TestFunction N (unitaryPQ N p q) → N.R)
    (f f' : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)) (c : Elem (unitaryPQ N p q) → N.C) : Prop :=
  ∀ (x : Elem (unitaryPQ N p q)) (u : Elem (unitaryPQ N p q) → N.C),
    (∀ y z : Elem (unitaryPQ N p q), product x.val z.val = y.val → u y = inner (f y) (f' z)) → IsIntegral H u (c x)

/-- **The squared `L²` norm of every coordinate of `d` is at most `ε`**: every test function `φ` with
`0 ≤ φ ≤ |d_x|²` has `H φ ≤ ε`. -/
noncomputable def HasSquareIntegralAtMost (H : TestFunction N (unitaryPQ N p q) → N.R) {J : Type}
    (d : Elem (unitaryPQ N p q) → Vec N.C J) (ε : N.R) : Prop :=
  ∀ x (φ : TestFunction N (unitaryPQ N p q)), (∀ g, 0 ≤ φ.val g ∧ φ.val g ≤ Complex.normSq (d g x)) → H φ ≤ ε

/-- **The space `S` is irreducible under left translation, in `L²`**: for non-zero `f` in `S`, every `f'` in `S` is
an `L²` limit of combinations `∑ c_r L(h_r) f` of left translates of `f`, where `L(h) f(g) = f(h⁻¹ g)`. -/
noncomputable def IsIrreducibleUnderTranslation (H : TestFunction N (unitaryPQ N p q) → N.R) {J : Type}
    (S : Subset (Elem (unitaryPQ N p q) → Vec N.C J)) : Prop :=
  ∀ f f', f ∈ S → f' ∈ S → ¬ f = (fun _ => zero N) → ∀ ε : N.R, 0 < ε →
    ∃ (R : Type) (_ : Finite R) (h : R → Elem (unitaryPQ N p q)) (c : R → N.C) (d : Elem (unitaryPQ N p q) → Vec N.C J),
      (∀ (g : Elem (unitaryPQ N p q)) (w : R → Elem (unitaryPQ N p q)), (∀ r, product (h r).val (w r).val = g.val) →
        ∀ x, d g x = f' g x - ∑ r, c r * f (w r) x) ∧
      HasSquareIntegralAtMost H d ε

/-! ## `K`-types -/

/-- **The `K`-type `C ⊗ D` occurs in the square-integrable solutions**: there is a non-zero function
`Φ : U(p,q) → Hom(C ⊗ D, A ⊗ B)` whose columns are square-integrable solutions and which is covariant on the left,
`Φ(k g) = Φ(g) (C(k_p) ⊗ D(k_q))⁻¹`. Such a `Φ` is a `K`-map from `C ⊗ D` into the solutions under left translation;
the kernel of the book is such a `Φ` for `C ⊗ D = A ⊗ B`. -/
noncomputable def OccursIn (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB) {JC JD : Type} [Finite JC] [Finite JD] (C : Un N p → Matrix N.C JC JC)
    (D : Un N q → Matrix N.C JD JD) :
    Prop :=
  ∃ Φ : Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JC JD), ¬ (Φ = fun _ _ _ => 0) ∧
    (∀ e : Pair JC JD, IsSolution hG hc hR a b A B (fun g x => Φ g x e)) ∧
    ∀ (g kg : Elem (unitaryPQ N p q)) (k : Elem (maxCompact N p q)) (kp : Un N p) (kq : Un N q),
      kg.val = product k.val g.val → IsUpperBlock k.val kp.val → IsLowerBlock k.val kq.val →
      product (Φ kg) (kron (C kp) (D kq)) = Φ g

end

/-- **`(c | d)` is `(a | b)` plus a sum of positive roots**, for the chamber of the discrete series with lowest type
`(a | b)`: `(c | d)` lies in every set of pairs of weights which contains `(a | b)` and is closed under adding a
positive root. The positive roots are `e_s − e_t` with `λ_s > λ_t`; in terms of `x` and `y` they are `e_i − e_{i'}`
(`i < i'`) and `e_{j̄} − e_{j̄'}` (`j < j'`) within the blocks, `e_i − e_{j̄}` when `x_i > y_j`, and `e_{j̄} − e_i` when
`y_j > x_i`. -/
noncomputable def IsAboveByPositiveRoots {N : NumberSystem} {p q : N.Z} [Finite (Index N p)] [Finite (Index N q)]
    (a : Weight N p) (b : Weight N q) (c : Weight N p) (d : Weight N q) : Prop :=
  ∀ S : Subset (Pair (Weight N p) (Weight N q)), (⟨a, b⟩ : Pair (Weight N p) (Weight N q)) ∈ S →
    (∀ (u : Weight N p) (w : Weight N q), (⟨u, w⟩ : Pair (Weight N p) (Weight N q)) ∈ S →
      (∀ i i' : Index N p, i.val < i'.val → (⟨raise (lower u i') i, w⟩ : Pair (Weight N p) (Weight N q)) ∈ S) ∧
      (∀ j j' : Index N q, j.val < j'.val → (⟨u, raise (lower w j') j⟩ : Pair (Weight N p) (Weight N q)) ∈ S) ∧
      (∀ i j, rowY b j < rowX a i → (⟨raise u i, lower w j⟩ : Pair (Weight N p) (Weight N q)) ∈ S) ∧
      (∀ i j, rowX a i < rowY b j → (⟨lower u i, raise w j⟩ : Pair (Weight N p) (Weight N q)) ∈ S)) →
    (⟨c, d⟩ : Pair (Weight N p) (Weight N q)) ∈ S

/-- The integer `n` as a complex number. -/
noncomputable def toC {N : NumberSystem} (n : N.Z) : N.C := Complex.ofReal (N.cast n)

/-- **`c(η) = (η, η + 2ρ_c)`** for the weight `η = (c | d)` of `K`, with the Euclidean product of weights and
`2ρ_c = (p − 1, p − 3, …, 1 − p | q − 1, …, 1 − q)`: `c(η) = ∑ c_i (c_i + p + 1 − 2i) + ∑ d_j (d_j + q + 1 − 2j)`. -/
noncomputable def casimirValue {N : NumberSystem} {p q : N.Z} [Finite (Index N p)] [Finite (Index N q)]
    (c : Weight N p) (d : Weight N q) : N.R :=
  (∑ i, toC (c i * (c i + p + 1 - (i.val + i.val))) + ∑ j, toC (d j * (d j + q + 1 - (j.val + j.val)))).re

/-- **The opposite-sign gaps of the signed parameter `λ` are at least `G`.** Sorting the integers `x_i`, `y_j`
decreasingly and subtracting `(n + 1)/2 − l` at position `l` gives `λ`; so for `i` in the first block and `j` in the
second, `|λ_i − λ_{j̄}| = |x_i − y_j| − 1 − (the number of other entries strictly between x_i and y_j)`. -/
noncomputable def HasOppositeGap {N : NumberSystem} {p q : N.Z} [Finite (Index N p)] [Finite (Index N q)]
    (G : N.R) (a : Weight N p) (b : Weight N q) : Prop :=
  ∀ (i : Index N p) (j : Index N q) (c₁ c₂ : N.Z),
    HasSize N (Elem fun i' : Index N p => (rowX a i' - rowX a i) * (rowX a i' - rowY b j) < 0) c₁ →
    HasSize N (Elem fun j' : Index N q => (rowY b j' - rowX a i) * (rowY b j' - rowY b j) < 0) c₂ →
    G + N.cast (1 + c₁ + c₂) ≤ N.cast (rowX a i - rowY b j) ∨ G + N.cast (1 + c₁ + c₂) ≤ N.cast (rowY b j - rowX a i)

section

variable {N : NumberSystem} {p q : N.Z} [Finite (Index N (p + q))]
  (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
  [Finite (Index N p)] [Finite (Index N q)] {JA JB : Type} [Finite JA] [Finite JB]

/-! ## The type kernel -/

/-- **`e` is the type kernel for the Haar integral `H`, with the vector `v`**: `F` is the kernel, `v = v_A ⊗ v_B` is a
unit vector, product of highest weight vectors of `A` and `B`, the coefficient `ψ(g) = ⟨v, F(g) v⟩` has
`∫ |ψ|² = s` with `d s = 1` (`d` is the formal degree), and `e(g) = d ψ̄(g)`. With `F(g) = ι* π(g)⁻¹ ι` this is the
usual `e(g) = d ⟨v, π(g) v⟩`. -/
noncomputable def IsTypeKernel (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B)
    (H : TestFunction N (unitaryPQ N p q) → N.R) (v : Vec N.C (Pair JA JB)) (e : Elem (unitaryPQ N p q) → N.C) :
    Prop :=
  ∃ (F : Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JA JB)) (vA : Vec N.C JA) (vB : Vec N.C JB) (d s : N.R),
    IsKernel hG hc hR a b A B F ∧ IsHighestWeightVector A hA a vA ∧ IsHighestWeightVector B hB b vB ∧
    (∀ x : Pair JA JB, v x = vA x.fst * vB x.snd) ∧ inner v v = 1 ∧
    IsIntegral H (fun g => Complex.ofReal (Complex.normSq (inner v (apply (F g) v)))) (Complex.ofReal s) ∧
    d * s = 1 ∧ ∀ g, e g = Complex.ofReal d * conj (inner v (apply (F g) v))

/-! ## Bounded solutions with two compact types -/

/-- **`Φ : U(p,q) → Hom(C ⊗ D, A ⊗ B)` is bounded and bi-covariant**: its columns are smooth solutions, it is bounded,
and `Φ(k g) = Φ(g) (C(k_p) ⊗ D(k_q))⁻¹` for `k` in `K` (covariance on the right is that of its columns). -/
noncomputable def IsBoundedBiCovariant (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB) {JC JD : Type} [Finite JC] [Finite JD] (C : Un N p → Matrix N.C JC JC)
    (D : Un N q → Matrix N.C JD JD)
    (Φ : Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JC JD)) : Prop :=
  (∀ e : Pair JC JD, IsSmoothSolution hG hc hR a b A B (fun g x => Φ g x e)) ∧
  (∃ M : N.R, ∀ g x e, Complex.normSq (Φ g x e) ≤ M) ∧
  ∀ (g kg : Elem (unitaryPQ N p q)) (k : Elem (maxCompact N p q)) (kp : Un N p) (kq : Un N q),
    kg.val = product k.val g.val → IsUpperBlock k.val kp.val → IsLowerBlock k.val kq.val →
    product (Φ kg) (kron (C kp) (D kq)) = Φ g

/-- **`X` is a direction of `𝔭`**: a Hermitian matrix whose entries vanish within the blocks. These are the
off-diagonal elements of the Lie algebra of `U(p,q)`. -/
noncomputable def IsNoncompactDirection (X : Matrix N.C (Idx N p q) (Idx N p q)) : Prop :=
  adjoint X = X ∧ ∀ r s : Idx N p q, (r.val ≤ p ↔ s.val ≤ p) → X r s = 0

/-- `q k = sᵏ` for `k ≥ 0`. -/
noncomputable def IsRealPowers (s : N.R) (q : N.Z → N.R) : Prop := q 0 = 1 ∧ ∀ k : N.Z, 0 ≤ k → q (k + 1) = q k * s

/-- `|X|² = ∑ |X_{rs}|²`. -/
noncomputable def matrixNormSq {I : Type} [Finite I] (X : Matrix N.C I I) : N.R :=
  (∑ r, ∑ s, Complex.ofReal (Complex.normSq (X r s))).re

/-- **`Φ` vanishes to order `j` at `1` in the directions of `𝔭`**: `|Φ(exp X)|² ≤ C |X|^{2j}` for the directions `X`
of `𝔭` near `0`, coordinate by coordinate. -/
noncomputable def VanishesToOrder {JC JD : Type} (Φ : Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JC JD))
    (j : N.Z) : Prop :=
  ∃ C δ : N.R, 0 < δ ∧ ∀ (X : Matrix N.C (Idx N p q) (Idx N p q)) (g : Elem (unitaryPQ N p q)) (pw : N.Z → N.R),
    IsNoncompactDirection X → matrixNormSq X < δ → g.val = exp X 1 → IsRealPowers (matrixNormSq X) pw →
    ∀ x e, Complex.normSq (Φ g x e) ≤ C * pw j

/-! ## Unipotent radicals of parabolic subgroups -/

/-- `⟨u, J w⟩`, the Hermitian form of `U(p,q)`. -/
noncomputable def formJ (u w : Vec N.C (Idx N p q)) : N.C := inner u (apply (signMatrix N p q) w)

/-- The orthogonal complement `U^⊥` for the form `⟨u, J w⟩`. -/
noncomputable def orthogonal (U : Subset (Vec N.C (Idx N p q))) : Subset (Vec N.C (Idx N p q)) :=
  fun w => ∀ u, u ∈ U → formJ u w = 0

/-- **`U₁ ⊊ U₂ ⊊ ⋯ ⊊ U_k` is a flag of non-zero isotropic subspaces** of `ℂⁿ` for the form `⟨u, J w⟩`, `k ≥ 1`. Their
stabilizers in `U(p,q)` are the proper real parabolic subgroups. -/
noncomputable def IsIsotropicFlag (k : N.Z) (U : N.Z → Subset (Vec N.C (Idx N p q))) : Prop :=
  1 ≤ k ∧
  (∀ i, 1 ≤ i → i ≤ k → IsSubspace (U i) ∧ (∃ u, u ∈ U i ∧ ¬ u = zero N) ∧ ∀ u w, u ∈ U i → w ∈ U i → formJ u w = 0) ∧
  ∀ i, 1 ≤ i → i < k → Included (U i) (U (i + 1)) ∧ ¬ Included (U (i + 1)) (U i)

/-- **The unipotent radical of the stabilizer of the flag**: the `n` in `U(p,q)` which act trivially on the successive
quotients of `0 ⊂ U₁ ⊂ ⋯ ⊂ U_k ⊆ U_k^⊥ ⊂ ⋯ ⊂ U₁^⊥ ⊂ ℂⁿ`: `(n − 1)` maps each term into the preceding one. -/
noncomputable def unipotentRadical (k : N.Z) (U : N.Z → Subset (Vec N.C (Idx N p q))) :
    Subset (Matrix N.C (Idx N p q) (Idx N p q)) := fun n =>
  n ∈ unitaryPQ N p q ∧
  let δ : Vec N.C (Idx N p q) → Vec N.C (Idx N p q) := fun v r => apply n v r - v r
  (∀ v, v ∈ U 1 → δ v = zero N) ∧
  (∀ i, 1 < i → i ≤ k → ∀ v, v ∈ U i → δ v ∈ U (i - 1)) ∧
  (∀ v, v ∈ orthogonal (U k) → δ v ∈ U k) ∧
  (∀ i, 1 < i → i ≤ k → ∀ v, v ∈ orthogonal (U (i - 1)) → δ v ∈ orthogonal (U i)) ∧
  ∀ v, δ v ∈ orthogonal (U 1)

/-! ## The operator norm -/

/-- `|v|² = ⟨v, v⟩`. -/
noncomputable def vecNormSq {J : Type} [Finite J] (v : Vec N.C J) : N.R := (inner v v).re

/-- **`R = ‖u‖_op`**: the least `R ≥ 0` with `|u v| ≤ R |v|` for every vector `v`. -/
noncomputable def IsOperatorNorm {I : Type} [Finite I] (u : Matrix N.C I I) (R : N.R) : Prop :=
  0 ≤ R ∧ (∀ v, vecNormSq (apply u v) ≤ R * R * vecNormSq v) ∧
    ∀ R', 0 ≤ R' → (∀ v, vecNormSq (apply u v) ≤ R' * R' * vecNormSq v) → R ≤ R'

end

/-! # Part 3: the claims

The data of every claim: `p, q ≥ 0` with `n = p + q ≥ 1`; dominant weights `a` of `U(p)` and `b` of `U(q)` forming a
discrete series pair (gap condition with gap `2`); irreducible representations `A` and `B` with these highest weights.
-/

/-- **`(a | b)`, `A`, `B` are the data of a discrete series**: `a` and `b` are dominant, `(a | b)` is a discrete series
pair, and `A`, `B` are irreducible with highest weights `a` and `b`. -/
noncomputable def IsPairData {N : NumberSystem} {p q : N.Z} [Finite (Index N p)] [Finite (Index N q)] {JA JB : Type}
    [Finite JA] [Finite JB] (a : Weight N p) (b : Weight N q) (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B) : Prop :=
  IsDominant a ∧ IsDominant b ∧ HasGap (1 + 1) a b ∧
    IsIrreducible N A ∧ HasHighestWeight A hA a ∧ IsIrreducible N B ∧ HasHighestWeight B hB b

/-- **The solutions form a vector space**: `0` is a solution, and so are the sum of two solutions and a complex
multiple of a solution. -/
noncomputable def SolutionsSubspace : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))]
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (a : Weight N p) (b : Weight N q) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB),
    IsSolution hG hc hR a b A B (fun _ => zero N) ∧
    (∀ f f' f'' : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB), (∀ g x, f'' g x = f g x + f' g x) →
      IsSolution hG hc hR a b A B f → IsSolution hG hc hR a b A B f' → IsSolution hG hc hR a b A B f'') ∧
    ∀ (c : N.C) (f f' : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)), (∀ g x, f' g x = c * f g x) →
      IsSolution hG hc hR a b A B f → IsSolution hG hc hR a b A B f'

/-- **Left translates of solutions are solutions**: if `f` is a solution and `h` is in `U(p,q)`, then `g ↦ f(h g)`
is a solution. (Left translations commute with the right derivatives.) -/
noncomputable def SolutionsLeftInvariant : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))]
    (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q)) (hR : IsRealForm (unitaryPQ N p q))
    (a : Weight N p) (b : Weight N q) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N p → Matrix N.C JA JA)
    (B : Un N q → Matrix N.C JB JB) (h : Elem (unitaryPQ N p q)) (f f' : Elem (unitaryPQ N p q) → Vec N.C (Pair JA JB)),
    (∀ g g', g'.val = product h.val g.val → f' g = f g') →
    IsSolution hG hc hR a b A B f → IsSolution hG hc hR a b A B f'

/-- **Realization by Schmid's equations**, with the classification and lowest type. For the data of a discrete series:
* there is a non-zero square-integrable solution;
* the square-integrable solutions are irreducible under left translation, for every Haar integral;
* the lowest `K`-type `A ⊗ B` occurs exactly once: there is exactly one kernel;
* every `K`-type `C ⊗ D` which occurs has highest weight `(a | b)` plus a sum of positive roots.

Moreover every discrete series is realized in this way by exactly one pair; stating that needs discrete
series as abstract unitary representations, which this book does not have. -/
noncomputable def RealizationByEquations : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))],
    0 ≤ p → 0 ≤ q → 0 < p + q →
    ∀ (a : Weight N p) (b : Weight N q) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N p → Matrix N.C JA JA)
      (B : Un N q → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsPairData a b A B hA hB →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)),
      (∃ f, IsSolution hG hc hR a b A B f ∧ ¬ f = (fun _ => zero N)) ∧
      (∀ H, IsHaarIntegral H → IsIrreducibleUnderTranslation H (fun f => IsSolution hG hc hR a b A B f)) ∧
      (∃! F, IsKernel hG hc hR a b A B F) ∧
      ∀ (JC JD : Type) [Finite JC] [Finite JD] (C : Un N p → Matrix N.C JC JC) (D : Un N q → Matrix N.C JD JD)
        (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D) (c : Weight N p) (d : Weight N q),
        IsIrreducible N C → HasHighestWeight C hC c → IsIrreducible N D → HasHighestWeight D hD d →
        OccursIn hG hc hR a b A B C D → IsAboveByPositiveRoots a b c d

/-- **Bounded solutions with two compact types.** For the data of an integrable
discrete series (gap `n + 1`) and an irreducible representation `C ⊗ D` of `K` with highest weight `ν = (c | d)`:
* the bounded bi-covariant `Φ : U(p,q) → Hom(C ⊗ D, A ⊗ B)` form a finite-dimensional space;
* if such a `Φ ≠ 0` vanishes to order `j` at `1` in the directions of `𝔭`, then `6 j ≤ c(ν) − c(μ)`, `μ = (a | b)`;
* for `C ⊗ D = A ⊗ B`, every such `Φ` is a multiple of the kernel: `Φ(g) = F(g) Φ(1)` with `Φ(1)` scalar.

These functions are moreover real analytic; this book has no real analytic functions. -/
noncomputable def BoundedBiCovariant : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))],
    0 ≤ p → 0 ≤ q → 0 < p + q →
    ∀ (a : Weight N p) (b : Weight N q) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N p → Matrix N.C JA JA)
      (B : Un N q → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsPairData a b A B hA hB → HasGap (p + q + 1) a b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)),
      (∀ (JC JD : Type) [Finite JC] [Finite JD] (C : Un N p → Matrix N.C JC JC) (D : Un N q → Matrix N.C JD JD)
        (hC : IsRepresentationOfUn C) (hD : IsRepresentationOfUn D) (c : Weight N p) (d : Weight N q),
        IsIrreducible N C → HasHighestWeight C hC c → IsIrreducible N D → HasHighestWeight D hD d →
        (∃ (R : Type) (_ : Finite R) (E : R → Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JC JD)),
          (∀ r, IsBoundedBiCovariant hG hc hR a b A B C D (E r)) ∧
          ∀ Φ, IsBoundedBiCovariant hG hc hR a b A B C D Φ →
            ∃ t : R → N.C, ∀ g x e, Φ g x e = ∑ r, t r * E r g x e) ∧
        ∀ (Φ : Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JC JD)) (j : N.Z),
          IsBoundedBiCovariant hG hc hR a b A B C D Φ → ¬ (Φ = fun _ _ _ => 0) → 0 ≤ j →
          VanishesToOrder Φ j →
          N.cast (j + j + j + j + j + j) ≤ casimirValue c d - casimirValue a b) ∧
      ∀ (F Φ : Elem (unitaryPQ N p q) → Matrix N.C (Pair JA JB) (Pair JA JB)),
        IsKernel hG hc hR a b A B F → IsBoundedBiCovariant hG hc hR a b A B A B Φ →
        ∃ t : N.C, ∀ g x e, Φ g x e = t * F g x e

/-- **Reproducing a bounded solution.** For the data of an integrable
discrete series (gap `n + 1`), a Haar integral `H` and the type kernel `e` for `H`, with the vector `v`, every bounded
smooth solution `F` satisfies `∫ e(g) ⟨v, F(x g)⟩ dg = ⟨v, F(x)⟩` for every `x`. -/
noncomputable def ReproducingBounded : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))],
    0 ≤ p → 0 ≤ q → 0 < p + q →
    ∀ (a : Weight N p) (b : Weight N q) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N p → Matrix N.C JA JA)
      (B : Un N q → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsPairData a b A B hA hB → HasGap (p + q + 1) a b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)) (H : TestFunction N (unitaryPQ N p q) → N.R) (v : Vec N.C (Pair JA JB))
        (e : Elem (unitaryPQ N p q) → N.C),
      IsHaarIntegral H → IsTypeKernel hG hc hR a b A B hA hB H v e →
      ∀ F, IsSmoothSolution hG hc hR a b A B F → IsBoundedFunction F →
        ∀ (x : Elem (unitaryPQ N p q)) (u : Elem (unitaryPQ N p q) → N.C),
          (∀ g xg : Elem (unitaryPQ N p q), xg.val = product x.val g.val → u g = e g * inner v (F xg)) →
          IsIntegral H u (inner v (F x))

/-- **Type kernels are cuspidal.** For the data of an integrable discrete series (gap `n + 1`), a Haar integral `H`
and the type kernel `e` for `H`: `e` is integrable, and for the unipotent radical `N` of every proper real parabolic
subgroup, every Haar integral on `N` and all `x`, `y`, the integral `∫_N e(x n y) dn` converges absolutely and
vanishes. -/
noncomputable def TypeKernelCuspidal : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))],
    0 ≤ p → 0 ≤ q → 0 < p + q →
    ∀ (a : Weight N p) (b : Weight N q) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N p → Matrix N.C JA JA)
      (B : Un N q → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsPairData a b A B hA hB → HasGap (p + q + 1) a b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)) (H : TestFunction N (unitaryPQ N p q) → N.R) (v : Vec N.C (Pair JA JB))
        (e : Elem (unitaryPQ N p q) → N.C),
      IsHaarIntegral H → IsTypeKernel hG hc hR a b A B hA hB H v e →
      IsIntegrable H e ∧
      ∀ (k : N.Z) (U : N.Z → Subset (Vec N.C (Idx N p q))), IsIsotropicFlag k U →
        ∀ (HN : TestFunction N (unipotentRadical k U) → N.R), IsHaarIntegral HN →
        ∀ (x y : Elem (unitaryPQ N p q)) (u : Elem (unipotentRadical k U) → N.C),
          (∀ (n : Elem (unipotentRadical k U)) (g : Elem (unitaryPQ N p q)),
            g.val = product x.val (product n.val y.val) → u n = e g) →
          IsIntegral HN u 0

/-- **Weighted decay.** Let `β ≥ 0`. For the data of a discrete series whose
opposite-sign gaps are at least `β + n⁵`, every `K`-finite matrix coefficient `c` satisfies
`sup |c(u)| ‖u‖_op^β < ∞` and `∫ |c(u)| ‖u‖_op^{β + 1} du < ∞`. (The coefficients of the conjugate representation are
the complex conjugates, with the same absolute values.) -/
noncomputable def WeightedDecay [ExpLog.Claims] : Prop :=
  ∀ (N : NumberSystem) (p q : N.Z) [Finite (Index N p)] [Finite (Index N q)] [Finite (Index N (p + q))],
    0 ≤ p → 0 ≤ q → 0 < p + q →
    ∀ (a : Weight N p) (b : Weight N q) (JA JB : Type) [Finite JA] [Finite JB] (A : Un N p → Matrix N.C JA JA)
      (B : Un N q → Matrix N.C JB JB) (hA : IsRepresentationOfUn A) (hB : IsRepresentationOfUn B),
      IsPairData a b A B hA hB →
      ∀ β : N.R, 0 ≤ β →
      HasOppositeGap (β + N.cast ((p + q) * (p + q) * (p + q) * (p + q) * (p + q))) a b →
      ∀ (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedSet (unitaryPQ N p q))
        (hR : IsRealForm (unitaryPQ N p q)) (H : TestFunction N (unitaryPQ N p q) → N.R),
      IsHaarIntegral H →
      ∀ f f' c, IsSolution hG hc hR a b A B f → IsSolution hG hc hR a b A B f' →
        IsLeftKFinite f → IsLeftKFinite f' → IsCoefficient H f f' c →
        (∃ M : N.R, ∀ (u : Elem (unitaryPQ N p q)) (R : N.R) (hR0 : 0 < R), IsOperatorNorm u.val R →
          Complex.normSq (c u) * ExpLog.rpow N R hR0 (β + β) ≤ M) ∧
        ∃ (w : Elem (unitaryPQ N p q) → N.R) (z : N.C),
          (∀ (u : Elem (unitaryPQ N p q)) (R : N.R) (hR0 : 0 < R), IsOperatorNorm u.val R →
            w u = ExpLog.rpow N R hR0 (β + 1)) ∧
          IsIntegral H (fun u => c u * Complex.ofReal (w u)) z

/-! ## Gaps used by later books -/

/-- `16 n²`, where `n = p + q`. -/
noncomputable def largeGap (N : NumberSystem) (p q : N.Z) : N.Z :=
  let four : N.Z := 1 + 1 + 1 + 1
  four * four * (p + q) * (p + q)

/-- `2`: the gap condition with gap `2` says exactly that `(a | b)` is the lowest `K`-type of a discrete series. -/
noncomputable def smallestGap (N : NumberSystem) (_p _q : N.Z) : N.Z := 1 + 1

/-- `2000 n³`, where `n = p + q`. -/
noncomputable def reproducingGap (N : NumberSystem) (p q : N.Z) : N.Z :=
  let ten : N.Z := 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  (1 + 1) * ten * ten * ten * (p + q) * (p + q) * (p + q)

end

/-- What this book claims and does not prove: the first claims; that the solutions form a vector space invariant
under left translation; the realization by Schmid's equations; bounded solutions with two compact types; the
reproducing formula for bounded solutions; cuspidality of type kernels and their weighted decay. -/
class Claims : Prop extends discreteSeries1 : TheoryLayer.DiscreteSeries.Claims1 where
  solutionsSubspace : SolutionsSubspace
  solutionsLeftInvariant : SolutionsLeftInvariant
  realizationByEquations : RealizationByEquations
  boundedBiCovariant : BoundedBiCovariant
  reproducingBounded : ReproducingBounded
  typeKernelCuspidal : TypeKernelCuspidal
  weightedDecay : WeightedDecay

end TheoryLayer.DiscreteSeries
