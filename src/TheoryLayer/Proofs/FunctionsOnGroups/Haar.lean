import Mathlib
import TheoryLayer.Books.FunctionsOnGroups
import TheoryLayer.Proofs.LieAlgebra
import TheoryLayer.Proofs.FunctionsOnGroups.Derivative

/-!
# The Haar integral on a closed group of matrices (helper for `TheoryLayer.Proofs.FunctionsOnGroups`)

Untrusted proof code. A closed group of matrices `G` (of the book) is made a locally compact Hausdorff topological
group of Mathlib, the type synonym `Grp hG hc` of `Elem G`:

* its product and identity are those of matrices, its inverse is chosen (`IsMatrixGroup.inv_mem`);
* its topology is the book's topology of `G` (`toMathlib`), induced by `mat : g ↦ toMatrix g` (`isInducing_mat`);
* `mat` is a closed embedding, so `Grp hG hc` is locally compact and Hausdorff.

`haarG hG hc` is Mathlib's Haar measure on it, and `haarIntegral hG hc φ` is the integral of the test function `φ`,
carried back to the book's real numbers. `isHaarIntegral` proves the book's properties. The bridge for square
integrability is `isSquareIntegrable_of_integrable`.
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnGroups

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (identity product)
open TheoryLayer.UnitaryGroup (matrixSpace)
open TheoryLayer.Topology (subsetSpace realSpace)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup groupSpace IsTestFunction TestFunction IsHaarIntegral
  IsSquareIntegrable IsContinuousFunction)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom toMatrix toMatrix_injective toMatrix_product toMatrix_identity)
open TheoryLayer.Proofs.LieAlgebra (ofMatrix toMatrix_ofMatrix toMathlib_matrixSpace realEquiv_normSq)
open TheoryLayer.Proofs.Topology1 (toMathlib continuous_iff isCompact_iff)
open TheoryLayer.Proofs.Topology2 (toMathlib_subsetSpace toMathlib_realSpace)
open scoped _root_.Topology
open MeasureTheory
open scoped Classical

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

section Group

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}

/-- `G` is closed in the space of matrices, in the sense of the book. -/
def IsClosedMatrix (G : Subset (I → I → N.C)) : Prop :=
  let _ := matrixSpace N I
  TheoryLayer.Topology.IsClosed G

variable (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

/-- **A closed group of matrices as a group of Mathlib**: a type synonym of `Elem G`. -/
@[nolint unusedArguments]
def Grp (_hG : IsMatrixGroup G) (_hc : IsClosedMatrix G) : Type := Elem G

/-- The matrix of Mathlib of an element of `G`. -/
noncomputable def mat (g : Grp hG hc) : Matrix I I ℂ := toMatrix N (g : Elem G).val

theorem mat_injective : Function.Injective (mat hG hc) := fun _ _ h =>
  Elem.ext' (toMatrix_injective N h)

/-- The chosen inverse of an element of `G`. -/
noncomputable def ginv (g : Elem G) : Elem G :=
  ⟨Classical.choose (hG.inv_mem g.val g.mem), (Classical.choose_spec (hG.inv_mem g.val g.mem)).1⟩

theorem product_ginv (g : Elem G) : product g.val (ginv hG g).val = identity I :=
  (Classical.choose_spec (hG.inv_mem g.val g.mem)).2.1

theorem ginv_product (g : Elem G) : product (ginv hG g).val g.val = identity I :=
  (Classical.choose_spec (hG.inv_mem g.val g.mem)).2.2

noncomputable instance : Mul (Grp hG hc) :=
  ⟨fun g h => (⟨product (g : Elem G).val (h : Elem G).val, hG.mul_mem _ _ (g : Elem G).mem (h : Elem G).mem⟩ :
    Elem G)⟩

noncomputable instance : One (Grp hG hc) := ⟨(⟨identity I, hG.one_mem⟩ : Elem G)⟩

noncomputable instance : Inv (Grp hG hc) := ⟨fun g => ginv hG (g : Elem G)⟩

theorem mul_val (g h : Grp hG hc) : ((g * h : Grp hG hc) : Elem G).val = product (g : Elem G).val (h : Elem G).val :=
  rfl

theorem mat_mul (g h : Grp hG hc) : mat hG hc (g * h) = mat hG hc g * mat hG hc h := by
  exact toMatrix_product N _ _

theorem mat_one : mat hG hc 1 = 1 := by
  classical
  exact toMatrix_identity N

theorem mat_inv_mul (g : Grp hG hc) : mat hG hc g⁻¹ * mat hG hc g = 1 := by
  rw [mat, mat, ← toMatrix_product, ← toMatrix_identity N]
  exact congrArg _ (ginv_product hG g)

theorem mat_inv (g : Grp hG hc) : mat hG hc g⁻¹ = (mat hG hc g)⁻¹ := by
  exact (Matrix.inv_eq_left_inv (mat_inv_mul hG hc g)).symm

noncomputable instance : Group (Grp hG hc) where
  mul_assoc a b c := mat_injective hG hc (by rw [mat_mul, mat_mul, mat_mul, mat_mul, _root_.mul_assoc])
  one_mul a := mat_injective hG hc (by rw [mat_mul, mat_one, _root_.one_mul])
  mul_one a := mat_injective hG hc (by rw [mat_mul, mat_one, _root_.mul_one])
  inv_mul_cancel a := mat_injective hG hc (by rw [mat_mul, mat_one, mat_inv_mul])

/-- The topology of `G` named by the book, as a topology of Mathlib. -/
noncomputable instance : TopologicalSpace (Grp hG hc) := @toMathlib (Elem G) (groupSpace G)

theorem isInducing_mat : Topology.IsInducing (mat hG hc) := by
  constructor
  show @toMathlib (Elem G) (@subsetSpace _ _ (matrixSpace N I) G) = _
  rw [@toMathlib_subsetSpace _ (matrixSpace N I), toMathlib_matrixSpace, induced_compose]
  rfl

theorem continuous_mat : Continuous (mat hG hc) := (isInducing_mat hG hc).continuous

noncomputable instance : IsTopologicalGroup (Grp hG hc) := by
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · rw [(isInducing_mat hG hc).continuous_iff]
    have : (mat hG hc ∘ fun p : Grp hG hc × Grp hG hc => p.1 * p.2) =
        fun p => mat hG hc p.1 * mat hG hc p.2 := funext fun p => mat_mul hG hc p.1 p.2
    rw [this]
    exact ((continuous_mat hG hc).comp continuous_fst).mul ((continuous_mat hG hc).comp continuous_snd)
  · rw [(isInducing_mat hG hc).continuous_iff]
    have : (mat hG hc ∘ fun g : Grp hG hc => g⁻¹) = fun g => (mat hG hc g)⁻¹ := funext fun g => mat_inv hG hc g
    rw [this, continuous_iff_continuousAt]
    intro g
    have hdet : IsUnit (mat hG hc g).det := by
      have h := congrArg Matrix.det (mat_inv_mul hG hc g)
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact (right_ne_zero_of_mul_eq_one h).isUnit
    exact (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hdet.unit)).comp
      (continuous_mat hG hc).continuousAt

theorem range_mat : Set.range (mat hG hc) = {M : Matrix I I ℂ | G (ofMatrix N M)} := by
  have hof : ∀ A : I → I → N.C, ofMatrix N (toMatrix N A) = A := fun A =>
    toMatrix_injective N (toMatrix_ofMatrix N _)
  ext M
  constructor
  · rintro ⟨g, rfl⟩
    show G (ofMatrix N (toMatrix N (g : Elem G).val))
    rw [hof]
    exact (g : Elem G).mem
  · intro hM
    exact ⟨(⟨ofMatrix N M, hM⟩ : Elem G), toMatrix_ofMatrix N M⟩

theorem isClosedEmbedding_mat : Topology.IsClosedEmbedding (mat hG hc) :=
  ⟨⟨isInducing_mat hG hc, mat_injective hG hc⟩, by
    rw [range_mat]
    exact (isClosed_matrix_iff G).1 hc⟩

instance : T2Space (Grp hG hc) := (isClosedEmbedding_mat hG hc).isEmbedding.t2Space

instance : LocallyCompactSpace (Grp hG hc) := by
  have : LocallyCompactSpace (Matrix I I ℂ) := inferInstanceAs (LocallyCompactSpace (I → I → ℂ))
  exact (isClosedEmbedding_mat hG hc).locallyCompactSpace

noncomputable instance : MeasurableSpace (Grp hG hc) := borel _

instance : BorelSpace (Grp hG hc) := ⟨rfl⟩

/-- **Mathlib's Haar measure on a closed group of matrices.** -/
noncomputable def haarG : Measure (Grp hG hc) := Measure.haar

instance : (haarG hG hc).IsHaarMeasure := by
  unfold haarG
  infer_instance

end Group

/-! ## Test functions -/

section TestFunctions

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

/-- The book's continuous real functions on `G` are Mathlib's (after `realEquiv`). -/
theorem continuous_real_iff (φ : Elem G → N.R) :
    (let _ := groupSpace G
     let _ := realSpace N
     TheoryLayer.Topology.Continuous φ) ↔ Continuous (fun g : Grp hG hc => realEquiv N.R (φ g)) := by
  show @TheoryLayer.Topology.Continuous (Elem G) N.R (groupSpace G) (realSpace N) φ ↔ _
  rw [@continuous_iff _ _ (groupSpace G) (realSpace N), toMathlib_realSpace]
  exact continuous_induced_rng

/-- A real function on `G` of the book as a real function of Mathlib on `Grp hG hc`. -/
noncomputable def rf (φ : Elem G → N.R) (g : Grp hG hc) : ℝ := realEquiv N.R (φ g)

/-- A test function is continuous. -/
theorem continuous_testFunction (φ : TestFunction N G) :
    Continuous (fun g : Grp hG hc => realEquiv N.R (φ.val g)) :=
  (continuous_real_iff hG hc φ.val).1 φ.mem.1

/-- A test function has compact support. -/
theorem hasCompactSupport_testFunction (φ : TestFunction N G) :
    HasCompactSupport (fun g : Grp hG hc => realEquiv N.R (φ.val g)) := by
  obtain ⟨S, hS, hzero⟩ := φ.mem.2
  change @TheoryLayer.Topology.IsCompact (Elem S) (@subsetSpace _ (Elem G) (groupSpace G) S) at hS
  rw [@isCompact_iff (Elem S) (@subsetSpace _ (Elem G) (groupSpace G) S),
    @toMathlib_subsetSpace (Elem G) (groupSpace G) S] at hS
  let τS : TopologicalSpace (Elem S) := TopologicalSpace.induced Elem.val (@toMathlib (Elem G) (groupSpace G))
  let v : Elem S → Grp hG hc := fun x => x.val
  have hv : @Continuous (Elem S) (Grp hG hc) τS _ v := continuous_induced_dom
  have hK : _root_.IsCompact (Set.range v) := @isCompact_range _ _ τS _ hS _ hv
  refine HasCompactSupport.intro hK fun g hg => ?_
  have hgS : ¬ S (g : Elem G) := fun h => hg ⟨⟨g, h⟩, rfl⟩
  rw [hzero _ hgS]
  exact map_zero (realEquiv N.R)

theorem integrable_testFunction (φ : TestFunction N G) :
    Integrable (rf hG hc φ.val) (haarG hG hc) :=
  (continuous_testFunction hG hc φ).integrable_of_hasCompactSupport (hasCompactSupport_testFunction hG hc φ)

/-- A continuous function with compact support, of Mathlib, is a test function of the book. -/
theorem isTestFunction_of (f : Grp hG hc → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    IsTestFunction N (fun g : Elem G => (realEquiv N.R).symm (f g)) := by
  refine ⟨(continuous_real_iff hG hc _).2 (by simpa using hf), ?_⟩
  refine ⟨fun g => g ∈ tsupport f, ?_, fun g hg => ?_⟩
  · show @TheoryLayer.Topology.IsCompact _ (@subsetSpace _ (Elem G) (groupSpace G) _)
    rw [@isCompact_iff _ (@subsetSpace _ (Elem G) (groupSpace G) _),
      @toMathlib_subsetSpace (Elem G) (groupSpace G) _]
    let τ : TopologicalSpace (Elem fun g : Elem G => g ∈ tsupport f) :=
      TopologicalSpace.induced Elem.val (inferInstance : TopologicalSpace (Grp hG hc))
    let v : (Elem fun g : Elem G => g ∈ tsupport f) → Grp hG hc := fun x => x.val
    have hind : @Topology.IsInducing _ (Grp hG hc) τ _ v := ⟨rfl⟩
    rw [← @isCompact_univ_iff _ τ, hind.isCompact_iff, Set.image_univ]
    have hfc' : _root_.IsCompact (tsupport f) := hfc
    convert hfc' using 1
    ext g
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.mem, fun h => ⟨⟨g, h⟩, rfl⟩⟩
  · have h0 := image_eq_zero_of_notMem_tsupport (f := f) (x := g) hg
    show (realEquiv N.R).symm (f g) = 0
    rw [h0, map_zero]

/-- **The Haar integral** of a test function: Mathlib's integral for the Haar measure, carried back to the book's
real numbers. -/
noncomputable def haarIntegral (φ : TestFunction N G) : N.R :=
  (realEquiv N.R).symm (∫ g, rf hG hc φ.val g ∂haarG hG hc)

theorem realEquiv_haarIntegral (φ : TestFunction N G) :
    realEquiv N.R (haarIntegral hG hc φ) = ∫ g, rf hG hc φ.val g ∂haarG hG hc := by
  simp [haarIntegral]

/-- **The Haar integral is a Haar integral of the book.** -/
theorem isHaarIntegral : IsHaarIntegral (haarIntegral hG hc) where
  add φ ψ χ h := by
    have e : ∀ g, rf hG hc χ.val g = rf hG hc φ.val g + rf hG hc ψ.val g :=
      fun g => by rw [rf, h g]; exact map_add (realEquiv N.R) _ _
    unfold haarIntegral
    simp only [e]
    rw [integral_add (integrable_testFunction hG hc φ) (integrable_testFunction hG hc ψ), map_add]
    rfl
  smul c φ χ h := by
    have e : ∀ g, rf hG hc χ.val g = realEquiv N.R c * rf hG hc φ.val g :=
      fun g => by rw [rf, h g]; exact map_mul (realEquiv N.R) _ _
    unfold haarIntegral
    simp only [e]
    rw [integral_const_mul, map_mul, OrderRingIso.symm_apply_apply]
    rfl
  positive φ h := by
    refine (le_def _ _).2 ?_
    have hint : 0 ≤ ∫ g, rf hG hc φ.val g ∂haarG hG hc :=
      integral_nonneg fun g => show 0 ≤ rf hG hc φ.val g from map_nonneg (realEquiv N.R) ((le_def _ _).1 (h g))
    have := (map_le_map_iff (realEquiv N.R).symm).2 hint
    rw [map_zero] at this
    exact this
  leftInvariant h φ χ hχ := by
    let h' : Grp hG hc := h
    have e : ∀ g, rf hG hc χ.val g = rf hG hc φ.val (h' * g) :=
      fun g => congrArg (realEquiv N.R) (hχ g (h' * g : Grp hG hc).mem)
    unfold haarIntegral
    simp only [e]
    rw [integral_mul_left_eq_self (fun g => rf hG hc φ.val g) h']
  nonzero := by
    obtain ⟨f, hfc, hf0, hfx⟩ := exists_continuous_nonneg_pos (1 : Grp hG hc)
    let φ0 : TestFunction N G := ⟨_, isTestFunction_of hG hc f f.continuous hfc⟩
    refine ⟨φ0, fun h0 => ?_⟩
    have hpos := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haarG hG hc) hfc hf0 hfx
    have h1 := realEquiv_haarIntegral hG hc φ0
    rw [h0, show realEquiv N.R Arithmetic.zero = 0 from map_zero (realEquiv N.R)] at h1
    have h2 : ∫ g, rf hG hc φ0.val g ∂haarG hG hc = ∫ g, f g ∂haarG hG hc :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => OrderRingIso.apply_symm_apply (realEquiv N.R) (f g))
    rw [h2] at h1
    exact hpos.ne' h1.symm

include hG hc in
/-- **A closed group of matrices has a Haar integral.** -/
theorem exists_isHaarIntegral : ∃ H : TestFunction N G → N.R, IsHaarIntegral H :=
  ⟨haarIntegral hG hc, isHaarIntegral hG hc⟩

/-! ## Continuous and square-integrable functions -/

/-- **The book's continuous functions on `G` are Mathlib's**, coordinate by coordinate (through `complexHom`). -/
theorem isContinuousFunction_iff {J : Type} (f : Elem G → J → N.C) :
    IsContinuousFunction N f ↔ ∀ j, Continuous (fun g : Grp hG hc => complexHom N (f g j)) := by
  show @TheoryLayer.Topology.Continuous (Elem G) (J → N.C) (groupSpace G)
    (@TheoryLayer.Topology.functionSpace _ J N.C (TheoryLayer.Topology.complexSpace N)) f ↔ _
  rw [@continuous_iff _ _ (groupSpace G) (@TheoryLayer.Topology.functionSpace _ J N.C
      (TheoryLayer.Topology.complexSpace N)),
    @TheoryLayer.Proofs.Topology2.toMathlib_functionSpace J N.C (TheoryLayer.Topology.complexSpace N),
    TheoryLayer.Proofs.Topology2.toMathlib_complexSpace]
  exact (@continuous_pi_iff (Grp hG hc) J (fun _ => N.C) _
    (fun _ => TopologicalSpace.induced (TheoryLayer.Proofs.Topology2.complexMap N.R) inferInstance) f).trans
    (forall_congr' fun j => continuous_induced_rng)

/-- **A continuous function whose coordinates have integrable `|f_j|²` for the Haar measure is square
integrable** in the sense of the book. -/
theorem isSquareIntegrable_of_integrable {J : Type} (f : Elem G → J → N.C) (hf : IsContinuousFunction N f)
    (hint : ∀ j, Integrable (fun g : Grp hG hc => Complex.normSq (complexHom N (f g j))) (haarG hG hc)) :
    IsSquareIntegrable f := by
  refine ⟨hf, haarIntegral hG hc, isHaarIntegral hG hc, fun j =>
    ⟨(realEquiv N.R).symm (∫ g : Grp hG hc, Complex.normSq (complexHom N (f g j)) ∂haarG hG hc), fun φ hφ => ?_⟩⟩
  refine (le_def _ _).2 ?_
  refine (map_le_map_iff (realEquiv N.R).symm).2 (integral_mono (integrable_testFunction hG hc φ) (hint j) ?_)
  intro g
  show realEquiv N.R (φ.val g) ≤ Complex.normSq (complexHom N (f g j))
  rw [← realEquiv_normSq]
  exact (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 (hφ g).2)

end TestFunctions

end TheoryLayer.Proofs.FunctionsOnGroups
