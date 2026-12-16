import Mathlib
import TheoryLayer.Proofs.DiscreteSeries.Glue

/-!
# Integrability on the book's `U(p,q)` from integrability on `U(diag ε)`

Untrusted proof code, a helper of `TheoryLayer.Proofs.DiscreteSeries.Existence`. The closed group `Grp hG hc` of the
proof of the book `FunctionsOnGroups` (the book's `U(p,q)` as a topological group of Mathlib) is isomorphic, as a
topological group, to the compact edition's `U(diag ε)` (`grpEquiv`). Haar measures correspond up to a factor, so a
function on `U(p,q)` bounded by `C (2/‖g‖)^c`, with `c > 8 n²`, is integrable for the Haar measure `haarG`
(`integrable_of_le_decay`), by the integration lemma `integral_decay_le` of the compact edition.
-/

noncomputable section

namespace TheoryLayer.Proofs.DiscreteSeries.L2

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.HighestWeight (Index)
open TheoryLayer.DiscreteSeries (Idx unitaryPQ)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_injective toMatrix_product)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp mat mat_mul isInducing_mat continuous_mat haarG IsClosedMatrix
  mul_val)
open TheoryLayer.Proofs.DiscreteSeries.Glue
open MeasureTheory Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable [TheoryLayer.DiscreteSeries.Claims1] {N : NumberSystem} {p q : N.Z}
  [TheoryLayer.Sets.Finite (Index N (Arithmetic.add p q))] [TheoryLayer.Sets.Finite (Index N p)]
  [TheoryLayer.Sets.Finite (Index N q)] (hG : IsMatrixGroup (unitaryPQ N p q)) (hc : IsClosedMatrix (unitaryPQ N p q))

theorem mat_eq (g : Grp hG hc) : mat hG hc g = ((toUS (g : Elem (unitaryPQ N p q)) : USign (sgn p q)) : Matrix _ _ ℂ) :=
  rfl

/-- The inverse of `toUS`. -/
def ofUS (u : USign (sgn p q)) : Grp hG hc :=
  (⟨ofMatrix N u.1.1, (mem_unitaryPQ_iff' _).2 (by rw [toMatrix_ofMatrix]; exact u.2)⟩ : Elem (unitaryPQ N p q))

/-- **`U(p,q)` of the book and `U(diag ε)` are isomorphic topological groups.** -/
def grpEquiv : Grp hG hc ≃ₜ* USign (sgn p q) where
  toFun g := toUS (g : Elem (unitaryPQ N p q))
  invFun := ofUS hG hc
  left_inv g := by
    apply TheoryLayer.Proofs.FunctionsOnGroups.mat_injective hG hc
    show toMatrix N (ofMatrix N _) = _
    rw [toMatrix_ofMatrix]; rfl
  right_inv u := by
    apply Subtype.ext; apply Units.ext
    show toMatrix N (ofMatrix N u.1.1) = u.1.1
    rw [toMatrix_ofMatrix]
  map_mul' g h := by
    apply Subtype.ext; apply Units.ext
    show toMatrix N ((g * h : Grp hG hc) : Elem (unitaryPQ N p q)).val = toMatrix N (g : Elem _).val * toMatrix N (h : Elem _).val
    rw [mul_val, toMatrix_product]
  continuous_toFun := by
    rw [continuous_U_iff_matrix]
    exact continuous_mat hG hc
  continuous_invFun := by
    rw [(isInducing_mat hG hc).continuous_iff]
    have : (mat hG hc ∘ ofUS hG hc) = fun u : USign (sgn p q) => u.1.1 := by
      funext u
      show toMatrix N (ofMatrix N u.1.1) = _
      rw [toMatrix_ofMatrix]
    rw [this]
    fun_prop


/-- **A function on `U(p,q)` with decay `(2/‖g‖)^c`, `c > 8 n²`, is integrable for the Haar measure.** -/
theorem integrable_of_le_decay [Nonempty (Idx N p q)] {F : Grp hG hc → ℝ} (hF : Continuous F) {c : ℕ}
    (hc8 : 8 * Fintype.card (Idx N p q) ^ 2 < c) (C : ℝ)
    (hb : ∀ g, ‖F g‖ ≤ C * (2 / ‖(grpEquiv hG hc g).1.1‖) ^ c) :
    Integrable F (haarG hG hc) := by
  set Φ := grpEquiv hG hc
  have hint : Integrable (fun u : USign (sgn p q) => (2 / ‖u.1.1‖) ^ c) volume := by
    have := (integral_decay_le (volume : Measure (USign (sgn p q))) IsProperMap.monoidHom_id hc8 1).1
    simpa using this
  have h2 : Integrable (F ∘ Φ.symm) volume := by
    refine (hint.const_mul C).mono' (hF.comp Φ.symm.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    have := hb (Φ.symm u)
    simpa using this
  have h3 : Integrable F (Measure.map Φ.symm volume) :=
    (Φ.symm.toHomeomorph.measurableEmbedding.integrable_map_iff).2 h2
  haveI : SecondCountableTopology (Grp hG hc) := (isInducing_mat hG hc).secondCountableTopology
  have h4 := Measure.isMulLeftInvariant_eq_smul (haarG hG hc) (Measure.map Φ.symm volume)
  rw [h4]
  exact h3.smul_measure ENNReal.coe_ne_top

end TheoryLayer.Proofs.DiscreteSeries.L2
