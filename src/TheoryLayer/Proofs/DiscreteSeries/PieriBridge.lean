import TheoryLayer.Proofs.DiscreteSeries.Pieri.Form
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Projectors
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Separation
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Flat
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Tensor
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Box
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Index
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Unitary
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Isotypic
import TheoryLayer.Proofs.DiscreteSeries.PieriBridge.Vanishing

/-!
# From the equations of the book `DiscreteSeries` to the Pieri projectors

Untrusted proof code. This folder connects the linear algebra of the folder `Pieri` (unitary highest weight modules
of `gl_p`, the operators `act 𝔸ᵀ` on `M ⊗ V` and `act 𝔸` on `M ⊗ V*`) with the books `HighestWeight` and
`DiscreteSeries`.

Notation. `A` is an irreducible representation of `U(p)` of the book on `ℂ^JA` with highest weight `a`, and `B` one of
`U(q)` on `ℂ^JB` with highest weight `b`. The rows are the index sets `Index N p`, `Index N q`, ordered by the value
(`indexLinearOrder`, a scoped instance of the namespace `TheoryLayer.Proofs.DiscreteSeries.PieriBridge`), and
`wtZ a`, `wtZ b` are the weights as functions to `ℤ`. `gen A i k` is the operator `dA(E_ik)` on `ℂ^JA` over Mathlib's
complex numbers, `𝔸 = (gen A i k)`.

* `Pieri/Form.lean`: unitary highest weight modules for a positive definite Hermitian form given as a function
  (`IsUnitaryHWForm`); the conclusions of the folder `Pieri` hold for them.
* `Projectors.lean`: the projectors `plusProj E a i`, `minusProj E a i`, the Lagrange basis polynomials of the
  characteristic identities evaluated at `𝔸ᵀ` and `𝔸`; they are complementary idempotents, commute with the
  gl-families of `M ⊗ V`, `M ⊗ V*`, and are self-adjoint.
* `Separation.lean` (Mathlib only): an invariant Hermitian form gives adjoints on the Lie algebra; a matrix
  intertwining the Lie algebra actions intertwines the group actions; and the separation lemma: intertwiners into an
  irreducible representation with highest weight `μ` separate the vectors of a subspace all of whose highest weight
  vectors have weight `μ`.
* `Flat.lean`: families `ι → (J → ℂ)` and vectors indexed by the pairs `(α, i)` of the book.
* `Tensor.lean`: the representations `π ⊗ V` and `π ⊗ V*` of the unitary group, their derivatives (the gl-families
  `tensorV`, `tensorVdual` of the folder `Pieri`), invariant forms, and separation for them.
* `Box.lean`: the operator `box X Y` on the derivative tensors, and separation for tensor products.
* `Index.lean`: the index set `{1, …, n}` of the book as a linearly ordered set of rows; `Pieri.rank i = i`.
* `Unitary.lean`: **B1.** `(ℂ^JA, gen A, v, wtZ a)` is a unitary highest weight module, for an invariant inner product
  obtained from the Schur model; hence the conclusions of the folder `Pieri` for `gen A` and `wtZ a`.
* `Isotypic.lean`: **B2.** If every intertwiner from `(A ⊗ V_p) ⊗ (B ⊗ V_q*)` to `C ⊗ D`, for all irreducible `C`, `D`
  with highest weights `a + e_i`, `b − e_j`, kills a vector `H`, then
  `box (plusProj (gen A) (wtZ a) i) (minusProj (gen B) (wtZ b) j) H = 0`; and the same with the roles of `V` and
  `V*` exchanged.
* `Vanishing.lean`: **B3.** For a smooth `f` satisfying the equations of the book: the component of `H₊ f(g)` for
  rows with `x_i < y_j` and the component of `H₋ f(g)` for rows with `y_j < x_i` vanish.
-/
