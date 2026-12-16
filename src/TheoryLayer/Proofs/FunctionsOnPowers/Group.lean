import Mathlib
import TheoryLayer.Books.FunctionsOnPowers
import TheoryLayer.Proofs.FunctionsOnGroups.Haar
import TheoryLayer.Proofs.FunctionsOnPowers.Measure

/-!
# The power `G^V` as a locally compact group of Mathlib, and its Haar integral

Untrusted proof code, a helper of `TheoryLayer.Proofs.FunctionsOnPowers`. For a closed group of matrices `G` (the
locally compact Hausdorff group `Grp hG hc` of `FunctionsOnGroups/Haar.lean`) and a finite set `V`:

* `Grp hG hc` is second countable (its topology is induced from the space of matrices), so its Haar measure `haarG`
  is σ-finite.
* **The power** `PGrp hG hc V = V → Grp hG hc` carries Mathlib's product instances: a group, a topological group,
  locally compact, Hausdorff, second countable; its σ-algebra is the product σ-algebra, which is the Borel σ-algebra
  (`Pi.borelSpace`). The book's topology of `G^V` (`powerSpace`, the book's `functionSpace V (Elem G)`) is the product
  topology (`toMathlib_powerSpace`, through `toMathlib_functionSpace`).
* **The Haar measure** of the power is the product `haarP = Measure.pi (fun _ => haarG)` of the Haar measures of the
  factors (a Haar measure by `Measure.pi.isHaarMeasure`).
* The bridges for test functions (`continuous_testFunctionP`, `hasCompactSupport_testFunctionP`,
  `isTestFunctionOnPower_of`) and for continuous functions (`isContinuousOnPower_iff`), as in
  `FunctionsOnGroups/Haar.lean`.
* **The Haar integral** `haarIntegralP` (the integral for `haarP`) is a Haar integral of the book
  (`isHaarIntegralP`), and every Haar integral of the book is a positive multiple of it (`exists_eq_mul_haarP`, from
  `exists_eq_mul_integral` of `FunctionsOnPowers/Measure.lean`).
-/

noncomputable section

namespace TheoryLayer.Proofs.FunctionsOnPowers

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.LinearAlgebra (product)
open TheoryLayer.Topology (subsetSpace realSpace)
open TheoryLayer.FunctionsOnGroups (IsMatrixGroup groupSpace)
open TheoryLayer.FunctionsOnPowers (Power powerSpace IsTestFunctionOnPower TestFunctionOnPower
  IsHaarIntegralOnPower IsContinuousOnPower)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Fields
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.UnitaryGroup2 (complexHom)
open TheoryLayer.Proofs.Topology1 (toMathlib continuous_iff isCompact_iff)
open TheoryLayer.Proofs.Topology2 (toMathlib_subsetSpace toMathlib_realSpace)
open TheoryLayer.Proofs.FunctionsOnGroups (Grp IsClosedMatrix isInducing_mat haarG)
open scoped TheoryLayer.Proofs.FunctionsOnGroups
open MeasureTheory
open scoped CompactlySupported

/-- A finite set of the book is a finite type of Mathlib (an instance of this file). -/
local instance finiteOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : _root_.Finite I := finite_of_finite I

/-- A finite set of the book is a `Fintype` (an instance of this file). -/
noncomputable local instance fintypeOfFinite {I : Type} [TheoryLayer.Sets.Finite I] : Fintype I :=
  Fintype.ofFinite I

/-! ## The factor -/

section Factor

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G)

/-- A closed group of matrices is second countable: its topology is induced from the space of matrices. -/
instance : SecondCountableTopology (Grp hG hc) := by
  have : SecondCountableTopology (Matrix I I ℂ) := inferInstanceAs (SecondCountableTopology (I → I → ℂ))
  exact (isInducing_mat hG hc).secondCountableTopology

end Factor

/-! ## The power as a group of Mathlib -/

section Power

variable {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I] {G : Subset (I → I → N.C)}
  (hG : IsMatrixGroup G) (hc : IsClosedMatrix G) (V : Type)

/-- **The power `G^V` as a group of Mathlib**: the product of copies of `Grp hG hc`, with Mathlib's product
instances. -/
abbrev PGrp : Type := V → Grp hG hc

variable [TheoryLayer.Sets.Finite V]

/-- **The Haar measure of the power**: the product of the Haar measures of the factors. -/
def haarP : Measure (PGrp hG hc V) := Measure.pi fun _ => haarG hG hc

instance : (haarP hG hc V).IsHaarMeasure := by
  unfold haarP
  infer_instance

end Power

/-! ## The book's space `G^V` is Mathlib's product -/

section Bridge

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I]
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) (hc : IsClosedMatrix G) (V : Type)

/-- **The book's topology of `G^V` is the product topology.** -/
theorem toMathlib_powerSpace :
    @toMathlib (Power V G) (powerSpace V G) = (inferInstance : TopologicalSpace (PGrp hG hc V)) := by
  show @toMathlib (V → Elem G) (@TheoryLayer.Topology.functionSpace _ V (Elem G) (groupSpace G)) = _
  rw [@TheoryLayer.Proofs.Topology2.toMathlib_functionSpace V (Elem G) (groupSpace G)]
  rfl

/-- The book's continuous real functions on `G^V` are Mathlib's (after `realEquiv`). -/
theorem continuous_real_iff (φ : Power V G → N.R) :
    (let _ := powerSpace V G
     let _ := realSpace N
     TheoryLayer.Topology.Continuous φ) ↔ Continuous (fun g : PGrp hG hc V => realEquiv N.R (φ g)) := by
  show @TheoryLayer.Topology.Continuous (Power V G) N.R (powerSpace V G) (realSpace N) φ ↔ _
  rw [@continuous_iff _ _ (powerSpace V G) (realSpace N), toMathlib_realSpace, toMathlib_powerSpace hG hc V]
  exact continuous_induced_rng

/-- **The book's continuous functions on `G^V` are Mathlib's**, coordinate by coordinate (through `complexHom`). -/
theorem isContinuousOnPower_iff {J : Type} (f : Power V G → J → N.C) :
    IsContinuousOnPower N f ↔ ∀ j, Continuous (fun g : PGrp hG hc V => complexHom N (f g j)) := by
  show @TheoryLayer.Topology.Continuous (Power V G) (J → N.C) (powerSpace V G)
    (@TheoryLayer.Topology.functionSpace _ J N.C (TheoryLayer.Topology.complexSpace N)) f ↔ _
  rw [@continuous_iff _ _ (powerSpace V G) (@TheoryLayer.Topology.functionSpace _ J N.C
      (TheoryLayer.Topology.complexSpace N)), toMathlib_powerSpace hG hc V,
    @TheoryLayer.Proofs.Topology2.toMathlib_functionSpace J N.C (TheoryLayer.Topology.complexSpace N),
    TheoryLayer.Proofs.Topology2.toMathlib_complexSpace]
  exact (@continuous_pi_iff (PGrp hG hc V) J (fun _ => N.C) _
    (fun _ => TopologicalSpace.induced (TheoryLayer.Proofs.Topology2.complexMap N.R) inferInstance) f).trans
    (forall_congr' fun j => continuous_induced_rng)

/-- A real function on `G^V` of the book as a real function of Mathlib on `PGrp hG hc V`. -/
def rfP (φ : Power V G → N.R) (g : PGrp hG hc V) : ℝ := realEquiv N.R (φ g)

/-- A test function is continuous. -/
theorem continuous_testFunctionP (φ : TestFunctionOnPower N V G) : Continuous (rfP hG hc V φ.val) :=
  (continuous_real_iff hG hc V φ.val).1 φ.mem.1

/-- A test function has compact support. -/
theorem hasCompactSupport_testFunctionP (φ : TestFunctionOnPower N V G) :
    HasCompactSupport (rfP hG hc V φ.val) := by
  obtain ⟨S, hS, hzero⟩ := φ.mem.2
  change @TheoryLayer.Topology.IsCompact (Elem S) (@subsetSpace _ (Power V G) (powerSpace V G) S) at hS
  rw [@isCompact_iff (Elem S) (@subsetSpace _ (Power V G) (powerSpace V G) S),
    @toMathlib_subsetSpace (Power V G) (powerSpace V G) S, toMathlib_powerSpace hG hc V] at hS
  let τS : TopologicalSpace (Elem S) :=
    TopologicalSpace.induced Elem.val (inferInstance : TopologicalSpace (PGrp hG hc V))
  let v : Elem S → PGrp hG hc V := fun x => x.val
  have hv : @Continuous (Elem S) (PGrp hG hc V) τS _ v := continuous_induced_dom
  have hK : _root_.IsCompact (Set.range v) := @isCompact_range _ _ τS _ hS _ hv
  refine HasCompactSupport.intro hK fun g hg => ?_
  have hgS : ¬ S (g : Power V G) := fun h => hg ⟨⟨g, h⟩, rfl⟩
  show realEquiv N.R (φ.val g) = 0
  rw [hzero _ hgS]
  exact map_zero (realEquiv N.R)

theorem integrable_testFunctionP [TheoryLayer.Sets.Finite V] (φ : TestFunctionOnPower N V G) :
    Integrable (rfP hG hc V φ.val) (haarP hG hc V) :=
  (continuous_testFunctionP hG hc V φ).integrable_of_hasCompactSupport (hasCompactSupport_testFunctionP hG hc V φ)

/-- A continuous function with compact support, of Mathlib, is a test function of the book. -/
theorem isTestFunctionOnPower_of (f : PGrp hG hc V → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    IsTestFunctionOnPower N V G (fun g : Power V G => (realEquiv N.R).symm (f g)) := by
  refine ⟨(continuous_real_iff hG hc V _).2 (by simpa using hf), ?_⟩
  refine ⟨fun g => g ∈ tsupport f, ?_, fun g hg => ?_⟩
  · show @TheoryLayer.Topology.IsCompact _ (@subsetSpace _ (Power V G) (powerSpace V G) _)
    rw [@isCompact_iff _ (@subsetSpace _ (Power V G) (powerSpace V G) _),
      @toMathlib_subsetSpace (Power V G) (powerSpace V G) _, toMathlib_powerSpace hG hc V]
    let τ : TopologicalSpace (Elem fun g : Power V G => g ∈ tsupport f) :=
      TopologicalSpace.induced Elem.val (inferInstance : TopologicalSpace (PGrp hG hc V))
    let v : (Elem fun g : Power V G => g ∈ tsupport f) → PGrp hG hc V := fun x => x.val
    have hind : @Topology.IsInducing _ (PGrp hG hc V) τ _ v := ⟨rfl⟩
    rw [← @isCompact_univ_iff _ τ, hind.isCompact_iff, Set.image_univ]
    have hfc' : _root_.IsCompact (tsupport f) := hfc
    convert hfc' using 1
    ext g
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.mem, fun h => ⟨⟨g, h⟩, rfl⟩⟩
  · have h0 := image_eq_zero_of_notMem_tsupport (f := f) (x := g) hg
    show (realEquiv N.R).symm (f g) = 0
    rw [h0, map_zero]

end Bridge

/-! ## The Haar integral of the power -/

section Haar

set_option linter.unusedSectionVars false

variable [TheoryLayer.FunctionsOnGroups.Claims] {N : NumberSystem} {I : Type} [TheoryLayer.Sets.Finite I]
  {G : Subset (I → I → N.C)} (hG : IsMatrixGroup G) (hc : IsClosedMatrix G) (V : Type) [TheoryLayer.Sets.Finite V]

/-- **The Haar integral on `G^V`** of a test function: Mathlib's integral for the product of the Haar measures,
carried back to the book's real numbers. -/
def haarIntegralP (φ : TestFunctionOnPower N V G) : N.R :=
  (realEquiv N.R).symm (∫ g, rfP hG hc V φ.val g ∂haarP hG hc V)

theorem realEquiv_haarIntegralP (φ : TestFunctionOnPower N V G) :
    realEquiv N.R (haarIntegralP hG hc V φ) = ∫ g, rfP hG hc V φ.val g ∂haarP hG hc V := by
  simp [haarIntegralP]

/-- **The Haar integral of the power is a Haar integral of the book.** -/
theorem isHaarIntegralP : IsHaarIntegralOnPower (haarIntegralP hG hc V) where
  add φ ψ χ h := by
    have e : ∀ g, rfP hG hc V χ.val g = rfP hG hc V φ.val g + rfP hG hc V ψ.val g :=
      fun g => by rw [rfP, h g]; exact map_add (realEquiv N.R) _ _
    unfold haarIntegralP
    simp only [e]
    rw [integral_add (integrable_testFunctionP hG hc V φ) (integrable_testFunctionP hG hc V ψ), map_add]
    rfl
  smul c φ χ h := by
    have e : ∀ g, rfP hG hc V χ.val g = realEquiv N.R c * rfP hG hc V φ.val g :=
      fun g => by rw [rfP, h g]; exact map_mul (realEquiv N.R) _ _
    unfold haarIntegralP
    simp only [e]
    rw [integral_const_mul, map_mul, OrderRingIso.symm_apply_apply]
    rfl
  positive φ h := by
    refine (le_def _ _).2 ?_
    have hint : 0 ≤ ∫ g, rfP hG hc V φ.val g ∂haarP hG hc V :=
      integral_nonneg fun g => show 0 ≤ rfP hG hc V φ.val g from
        map_nonneg (realEquiv N.R) ((le_def _ _).1 (h g))
    have := (map_le_map_iff (realEquiv N.R).symm).2 hint
    rw [map_zero] at this
    exact this
  leftInvariant h φ χ hχ := by
    let h' : PGrp hG hc V := h
    have e : ∀ g, rfP hG hc V χ.val g = rfP hG hc V φ.val (h' * g) :=
      fun g => congrArg (realEquiv N.R) (hχ g (h' * g : PGrp hG hc V) fun _ => rfl)
    unfold haarIntegralP
    simp only [e]
    rw [integral_mul_left_eq_self (fun g => rfP hG hc V φ.val g) h']
  nonzero := by
    obtain ⟨f, hfc, hf0, hfx⟩ := exists_continuous_nonneg_pos (1 : PGrp hG hc V)
    let φ0 : TestFunctionOnPower N V G := ⟨_, isTestFunctionOnPower_of hG hc V f f.continuous hfc⟩
    refine ⟨φ0, fun h0 => ?_⟩
    have hpos := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haarP hG hc V) hfc hf0 hfx
    have h1 := realEquiv_haarIntegralP hG hc V φ0
    rw [h0, show realEquiv N.R Arithmetic.zero = 0 from map_zero (realEquiv N.R)] at h1
    have h2 : ∫ g, rfP hG hc V φ0.val g ∂haarP hG hc V = ∫ g, f g ∂haarP hG hc V :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => OrderRingIso.apply_symm_apply (realEquiv N.R) (f g))
    rw [h2] at h1
    exact hpos.ne' h1.symm

/-! ## Every Haar integral is a multiple of `haarIntegralP` -/

/-- A continuous function with compact support of Mathlib, as a test function of the book. -/
def toTestP (f : C_c(PGrp hG hc V, ℝ)) : TestFunctionOnPower N V G :=
  ⟨_, isTestFunctionOnPower_of hG hc V f f.continuous f.hasCompactSupport⟩

/-- A test function of the book, as a continuous function with compact support of Mathlib. -/
def ofTestP (φ : TestFunctionOnPower N V G) : C_c(PGrp hG hc V, ℝ) :=
  ⟨⟨rfP hG hc V φ.val, continuous_testFunctionP hG hc V φ⟩, hasCompactSupport_testFunctionP hG hc V φ⟩

theorem toTestP_ofTestP (φ : TestFunctionOnPower N V G) : toTestP hG hc V (ofTestP hG hc V φ) = φ := by
  apply Elem.ext'
  funext g
  show (realEquiv N.R).symm (realEquiv N.R (φ.val g)) = φ.val g
  simp

/-- The positive linear functional on `C_c(G^V, ℝ)` of a Haar integral. -/
def posFunP {H : TestFunctionOnPower N V G → N.R} (hH : IsHaarIntegralOnPower H) :
    C_c(PGrp hG hc V, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => realEquiv N.R (H (toTestP hG hc V f))
      map_add' := fun f f' => by
        rw [hH.add (toTestP hG hc V f) (toTestP hG hc V f') (toTestP hG hc V (f + f')) (fun g => by
          show (realEquiv N.R).symm (f g + f' g) = _
          exact map_add (realEquiv N.R).symm _ _)]
        exact map_add (realEquiv N.R) _ _
      map_smul' := fun c f => by
        rw [hH.smul ((realEquiv N.R).symm c) (toTestP hG hc V f) (toTestP hG hc V (c • f)) (fun g => by
          show (realEquiv N.R).symm (c * f g) = _
          exact map_mul (realEquiv N.R).symm _ _)]
        show realEquiv N.R ((realEquiv N.R).symm c * _) = c * _
        rw [map_mul, OrderRingIso.apply_symm_apply] }
    (fun f hf => by
      show 0 ≤ realEquiv N.R (H (toTestP hG hc V f))
      have h0 := hH.positive (toTestP hG hc V f) (fun g => by
        refine (le_def _ _).2 ?_
        have := (map_le_map_iff (realEquiv N.R).symm).2 (show (0 : ℝ) ≤ f g from hf g)
        rw [map_zero] at this
        exact this)
      have := (map_le_map_iff (realEquiv N.R)).2 ((le_def _ _).1 h0)
      have z : realEquiv N.R Arithmetic.zero = 0 := map_zero _
      rwa [z] at this)

theorem posFunP_apply {H : TestFunctionOnPower N V G → N.R} (hH : IsHaarIntegralOnPower H)
    (f : C_c(PGrp hG hc V, ℝ)) : posFunP hG hc V hH f = realEquiv N.R (H (toTestP hG hc V f)) := rfl

/-- **A Haar integral of the book on `G^V` is a multiple of the integral for `haarP`**, by a positive factor. -/
theorem exists_eq_mul_haarP {H : TestFunctionOnPower N V G → N.R} (hH : IsHaarIntegralOnPower H) :
    ∃ a : ℝ, 0 < a ∧ ∀ φ : TestFunctionOnPower N V G,
      realEquiv N.R (H φ) = a * ∫ g, rfP hG hc V φ.val g ∂haarP hG hc V := by
  obtain ⟨a, ha, key⟩ := exists_eq_mul_integral (haarP hG hc V) (posFunP hG hc V hH) fun g f f' hf => by
    rw [posFunP_apply, posFunP_apply]
    congr 1
    refine hH.leftInvariant g (toTestP hG hc V f) (toTestP hG hc V f') fun x x' hx => ?_
    let x0 : PGrp hG hc V := x
    let x0' : PGrp hG hc V := x'
    have e : g * x0 = x0' := funext fun v => Elem.ext' (hx v).symm
    show (realEquiv N.R).symm (f' x0) = (realEquiv N.R).symm (f x0')
    rw [hf, e]
  have key' : ∀ φ : TestFunctionOnPower N V G,
      realEquiv N.R (H φ) = a * ∫ g, rfP hG hc V φ.val g ∂haarP hG hc V := fun φ => by
    have := key (ofTestP hG hc V φ)
    rw [posFunP_apply, toTestP_ofTestP] at this
    exact this
  refine ⟨a, lt_of_le_of_ne ha fun h => ?_, key'⟩
  obtain ⟨φ, hφ⟩ := hH.nonzero
  apply hφ
  have := key' φ
  rw [← h, zero_mul] at this
  rw [← (realEquiv N.R).symm_apply_apply (H φ), this, map_zero]
  rfl

end Haar

end TheoryLayer.Proofs.FunctionsOnPowers
