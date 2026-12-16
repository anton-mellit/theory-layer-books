import Mathlib
import TheoryLayer.Proofs.Logic
import TheoryLayer.Books.Topology
import TheoryLayer.Proofs.Topology1

/-!
# Proofs for the book `TheoryLayer.Books.Topology`

Untrusted proof code. The book assumes the claims of the book `Topology`; here the assumption is provided from their
proofs (`assumeTopology1`, a scoped instance). Each topology named by the book is identified with a topology of
Mathlib (`toMathlib_generatedBy`, `toMathlib_subsetSpace`, `toMathlib_functionSpace`, `toMathlib_pairSpace`,
`toMathlib_realSpace`, `toMathlib_complexSpace`), and the claims follow from Mathlib.
-/

noncomputable section

namespace TheoryLayer.Proofs.Topology2

open TheoryLayer.Numbers (Arithmetic Reals NumberSystem)
open TheoryLayer.Sets (Subset Elem Pair)
open TheoryLayer.Topology (IsTopology Topology)
open TheoryLayer.Topology (generatedBy subsetSpace functionSpace pairSpace realSpace complexSpace)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.Topology1 (toMathlib continuous_iff isHausdorff_iff)
open TheoryLayer.Proofs.Fields (re_add im_add re_neg im_neg complex_ext)

/-- The assumption of the book `Topology`, from the proofs of the claims of the book `Topology`. -/
scoped instance assumeTopology1 : TheoryLayer.Topology.Claims1 :=
  TheoryLayer.Proofs.Topology1.claims

/-! ## The open subsets of the book's spaces -/

theorem isOpen_generatedBy {X : Type} (B : Subset (Subset X)) (U : Subset X) :
    (generatedBy B).isOpen U ↔ ∀ T : Subset (Subset X), IsTopology T → (∀ V, B V → T V) → T U :=
  TheoryLayer.Proofs.Logic.the_spec (assumeTopology1.generatedExistsUnique X B) U

theorem isOpen_subsetSpace {X : Type} [TheoryLayer.Topology.TopologicalSpace X] (S : Subset X)
    (V : Subset (Elem S)) :
    @TheoryLayer.Topology.IsOpen (Elem S) (subsetSpace S) V ↔
      ∃ U : Subset X, TheoryLayer.Topology.IsOpen U ∧ V = TheoryLayer.Sets.preimage Elem.val U :=
  TheoryLayer.Proofs.Logic.the_spec (assumeTopology1.subsetExistsUnique X S) V

theorem isOpen_realSpace (N : NumberSystem) (U : Subset N.R) :
    @TheoryLayer.Topology.IsOpen N.R (realSpace N) U ↔
      ∀ x, U x → ∃ a b : N.R, a < x ∧ x < b ∧ ∀ y, a < y → y < b → U y :=
  TheoryLayer.Proofs.Logic.the_spec (assumeTopology1.realsExistsUnique N.R) U

theorem isOpen_complexSpace (N : NumberSystem) (U : Subset N.C) :
    @TheoryLayer.Topology.IsOpen N.C (complexSpace N) U ↔
      ∀ z, U z → ∃ ε : N.R, 0 < ε ∧ ∀ w : N.C,
        TheoryLayer.Numbers.Complex.normSq (Arithmetic.add w (Arithmetic.neg z)) < ε → U w :=
  TheoryLayer.Proofs.Logic.the_spec (assumeTopology1.complexExistsUnique N.R) U

/-! ## The bridge to Mathlib -/

/-- The book's generated topology is Mathlib's. -/
theorem toMathlib_generatedBy {X : Type} (B : Subset (Subset X)) :
    @toMathlib X ⟨generatedBy B⟩ = TopologicalSpace.generateFrom {s : Set X | B s} := by
  apply le_antisymm
  · apply le_generateFrom
    intro s hs
    exact (isOpen_generatedBy B s).2 fun T _ hB => hB s hs
  · intro s hs
    refine (isOpen_generatedBy B s).1 hs
      (fun U => @_root_.IsOpen X (TopologicalSpace.generateFrom {s : Set X | B s}) U) ?_ ?_
    · exact
        { univ := @isOpen_univ X (TopologicalSpace.generateFrom _)
          inter := fun U V hU hV => @_root_.IsOpen.inter X (TopologicalSpace.generateFrom _) U V hU hV
          unionOf := fun F hF => @isOpen_sUnion X (TopologicalSpace.generateFrom _) {U | F U} hF }
    · intro V hV
      exact TopologicalSpace.GenerateOpen.basic V hV

/-- The book's topology of a subset is the topology induced by the inclusion. -/
theorem toMathlib_subsetSpace {X : Type} [TheoryLayer.Topology.TopologicalSpace X] (S : Subset X) :
    @toMathlib (Elem S) (subsetSpace S) = TopologicalSpace.induced Elem.val (toMathlib X) := by
  ext V
  rw [@isOpen_induced_iff _ _ (toMathlib X)]
  constructor
  · intro h
    obtain ⟨U, hU, hV⟩ := (isOpen_subsetSpace S V).1 h
    exact ⟨U, hU, hV.symm⟩
  · rintro ⟨U, hU, hV⟩
    exact (isOpen_subsetSpace S V).2 ⟨U, hU, hV.symm⟩

/-- The book's space of functions is Mathlib's product. -/
theorem toMathlib_functionSpace (I Y : Type) [TheoryLayer.Topology.TopologicalSpace Y] :
    @toMathlib (I → Y) (functionSpace I Y) = @Pi.topologicalSpace I (fun _ => Y) (fun _ => toMathlib Y) := by
  refine (toMathlib_generatedBy _).trans ?_
  let _ := toMathlib Y
  apply le_antisymm
  · refine le_iInf fun i => ?_
    intro s hs
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hs
    exact TopologicalSpace.GenerateOpen.basic _ ⟨i, U, hU, rfl⟩
  · apply le_generateFrom
    rintro _ ⟨i, U, hU, rfl⟩
    exact (iInf_le (fun i => TopologicalSpace.induced (fun f : I → Y => f i) (toMathlib Y)) i) _
      (isOpen_induced_iff.2 ⟨{y | U y}, hU, rfl⟩)

/-- The book's space of pairs has the smallest topology making both projections continuous. -/
theorem toMathlib_pairSpace (X Y : Type) [TheoryLayer.Topology.TopologicalSpace X]
    [TheoryLayer.Topology.TopologicalSpace Y] :
    @toMathlib (Pair X Y) (pairSpace X Y) =
      TopologicalSpace.induced Pair.fst (toMathlib X) ⊓ TopologicalSpace.induced Pair.snd (toMathlib Y) := by
  refine (toMathlib_generatedBy _).trans ?_
  apply le_antisymm
  · refine le_inf ?_ ?_
    · intro s hs
      obtain ⟨U, hU, rfl⟩ := (@isOpen_induced_iff _ _ (toMathlib X) _ _).1 hs
      exact TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨U, hU, rfl⟩)
    · intro s hs
      obtain ⟨U, hU, rfl⟩ := (@isOpen_induced_iff _ _ (toMathlib Y) _ _).1 hs
      exact TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨U, hU, rfl⟩)
  · apply le_generateFrom
    rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    · exact (inf_le_left : TopologicalSpace.induced Pair.fst (toMathlib X) ⊓
        TopologicalSpace.induced Pair.snd (toMathlib Y) ≤ _) _
        ((@isOpen_induced_iff _ _ (toMathlib X) _ _).2 ⟨{x | U x}, hU, rfl⟩)
    · exact (inf_le_right : TopologicalSpace.induced Pair.fst (toMathlib X) ⊓
        TopologicalSpace.induced Pair.snd (toMathlib Y) ≤ _) _
        ((@isOpen_induced_iff _ _ (toMathlib Y) _ _).2 ⟨{x | U x}, hU, rfl⟩)

/-- The book's space of pairs is induced from Mathlib's product. -/
theorem toMathlib_pairSpace_prod (X Y : Type) [TheoryLayer.Topology.TopologicalSpace X]
    [TheoryLayer.Topology.TopologicalSpace Y] :
    @toMathlib (Pair X Y) (pairSpace X Y) =
      TopologicalSpace.induced (fun p : Pair X Y => (p.fst, p.snd))
        (@instTopologicalSpaceProd X Y (toMathlib X) (toMathlib Y)) := by
  rw [toMathlib_pairSpace]
  show _ = TopologicalSpace.induced _ (TopologicalSpace.induced Prod.fst _ ⊓ TopologicalSpace.induced Prod.snd _)
  rw [induced_inf, induced_compose, induced_compose]
  rfl

/-- The book's real numbers have the order topology. -/
theorem toMathlib_realSpace_order (N : NumberSystem) :
    @toMathlib N.R (realSpace N) = Preorder.topology N.R := by
  let _ : _root_.TopologicalSpace N.R := Preorder.topology N.R
  have : OrderTopology N.R := ⟨rfl⟩
  ext U
  rw [@isOpen_iff_mem_nhds _ (Preorder.topology N.R) _]
  refine (isOpen_realSpace N U).trans (forall₂_congr fun x _ => ?_)
  rw [mem_nhds_iff_exists_Ioo_subset]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ⟨ha, hb⟩, fun y hy => h y hy.1 hy.2⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    exact ⟨a, b, ha, hb, fun y hy1 hy2 => h ⟨hy1, hy2⟩⟩

/-- The book's real numbers have the topology induced from `ℝ`. -/
theorem toMathlib_realSpace (N : NumberSystem) :
    @toMathlib N.R (realSpace N) =
      TopologicalSpace.induced (realEquiv N.R) (inferInstance : _root_.TopologicalSpace ℝ) := by
  rw [toMathlib_realSpace_order]
  let _ : _root_.TopologicalSpace N.R := Preorder.topology N.R
  have : OrderTopology N.R := ⟨rfl⟩
  exact ((realEquiv N.R).toOrderIso.toHomeomorph.induced_eq).symm

/-- The book's complex numbers as Mathlib's. -/
noncomputable def complexMap (R : Type) [Reals R] (z : TheoryLayer.Numbers.Complex R) : ℂ :=
  ⟨realEquiv R z.re, realEquiv R z.im⟩

theorem complexMap_injective (R : Type) [Reals R] : Function.Injective (complexMap R) := by
  intro z w h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  exact complex_ext ((realEquiv R).injective h1) ((realEquiv R).injective h2)

theorem complexMap_surjective (R : Type) [Reals R] : Function.Surjective (complexMap R) := fun c =>
  ⟨⟨(realEquiv R).symm c.re, (realEquiv R).symm c.im⟩, by
    apply Complex.ext <;> simp [complexMap]⟩

theorem realEquiv_normSq_sub {R : Type} [Reals R] (w z : TheoryLayer.Numbers.Complex R) :
    realEquiv R (TheoryLayer.Numbers.Complex.normSq (Arithmetic.add w (Arithmetic.neg z))) =
      dist (complexMap R w) (complexMap R z) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  have h : TheoryLayer.Numbers.Complex.normSq (Arithmetic.add w (Arithmetic.neg z)) =
      (w.re + -z.re) * (w.re + -z.re) + (w.im + -z.im) * (w.im + -z.im) := rfl
  rw [h]
  simp only [map_add, map_mul, map_neg, complexMap, Complex.sub_re, Complex.sub_im]
  ring

/-- The book's complex numbers have the topology induced from `ℂ`. -/
theorem toMathlib_complexSpace (N : NumberSystem) :
    @toMathlib N.C (complexSpace N) =
      TopologicalSpace.induced (complexMap N.R) (inferInstance : _root_.TopologicalSpace ℂ) := by
  ext U
  rw [@isOpen_iff_mem_nhds _ (TopologicalSpace.induced _ _) _]
  refine (isOpen_complexSpace N U).trans (forall₂_congr fun z _ => ?_)
  rw [nhds_induced, (Metric.nhds_basis_ball.comap (complexMap N.R)).mem_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    have hε' : 0 < realEquiv N.R ε := by
      have := (map_lt_map_iff (realEquiv N.R)).2 hε
      rwa [map_zero] at this
    refine ⟨Real.sqrt (realEquiv N.R ε), Real.sqrt_pos.2 hε', fun w hw => h w ?_⟩
    have hw' : dist (complexMap N.R w) (complexMap N.R z) < Real.sqrt (realEquiv N.R ε) := hw
    have h2 : dist (complexMap N.R w) (complexMap N.R z) ^ 2 < realEquiv N.R ε := by
      have := Real.sq_sqrt hε'.le
      nlinarith [dist_nonneg (x := complexMap N.R w) (y := complexMap N.R z)]
    rw [← realEquiv_normSq_sub] at h2
    exact (map_lt_map_iff (realEquiv N.R)).1 h2
  · rintro ⟨r, hr, h⟩
    refine ⟨(realEquiv N.R).symm (r ^ 2), ?_, fun w hw => h ?_⟩
    · apply (map_lt_map_iff (realEquiv N.R)).1
      rw [map_zero, OrderRingIso.apply_symm_apply]
      positivity
    · have h2 := (map_lt_map_iff (realEquiv N.R)).2 hw
      rw [OrderRingIso.apply_symm_apply, realEquiv_normSq_sub] at h2
      show dist (complexMap N.R w) (complexMap N.R z) < r
      nlinarith [dist_nonneg (x := complexMap N.R w) (y := complexMap N.R z)]

/-! ## The claims -/

theorem continuousIntoSubset : TheoryLayer.Topology.ContinuousIntoSubset := by
  intro X Y _ _ S f
  show @TheoryLayer.Topology.Continuous X (Elem S) _ (subsetSpace S) f ↔ _
  rw [@continuous_iff X (Elem S) _ (subsetSpace S) f, continuous_iff, toMathlib_subsetSpace,
    continuous_induced_rng]
  rfl

theorem continuousIntoFunctions : TheoryLayer.Topology.ContinuousIntoFunctions := by
  intro X I Y _ _ f
  show @TheoryLayer.Topology.Continuous X (I → Y) _ (functionSpace I Y) f ↔ _
  rw [@continuous_iff X (I → Y) _ (functionSpace I Y) f, toMathlib_functionSpace,
    @continuous_pi_iff X I (fun _ => Y) (toMathlib X) (fun _ => toMathlib Y)]
  exact forall_congr' fun i => (continuous_iff _).symm

theorem continuousIntoPairs : TheoryLayer.Topology.ContinuousIntoPairs := by
  intro X Y Y' _ _ _ f
  show @TheoryLayer.Topology.Continuous X (Pair Y Y') _ (pairSpace Y Y') f ↔ _
  rw [@continuous_iff X (Pair Y Y') _ (pairSpace Y Y') f, toMathlib_pairSpace, continuous_inf_rng,
    continuous_induced_rng, continuous_induced_rng, continuous_iff, continuous_iff]
  rfl

theorem realsHausdorff : TheoryLayer.Topology.RealsHausdorff := by
  intro N
  show @TheoryLayer.Topology.IsHausdorff N.R (realSpace N)
  rw [@isHausdorff_iff N.R (realSpace N), toMathlib_realSpace_order]
  let _ : _root_.TopologicalSpace N.R := Preorder.topology N.R
  have : OrderTopology N.R := ⟨rfl⟩
  infer_instance

theorem complexHausdorff : TheoryLayer.Topology.ComplexHausdorff := by
  intro N
  show @TheoryLayer.Topology.IsHausdorff N.C (complexSpace N)
  rw [@isHausdorff_iff N.C (complexSpace N), toMathlib_complexSpace]
  let _ : _root_.TopologicalSpace N.C := TopologicalSpace.induced (complexMap N.R) inferInstance
  exact T2Space.of_injective_continuous (complexMap_injective N.R) continuous_induced_dom

/-- The claims of the book `TheoryLayer.Books.Topology`. -/
theorem claims : TheoryLayer.Topology.Claims where
  topology1 := assumeTopology1
  continuousIntoSubset := continuousIntoSubset
  continuousIntoFunctions := continuousIntoFunctions
  continuousIntoPairs := continuousIntoPairs
  realsHausdorff := realsHausdorff
  complexHausdorff := complexHausdorff

/-- The claims of `Topology` hold. -/
scoped instance assumeTopology : TheoryLayer.Topology.Claims := claims

end TheoryLayer.Proofs.Topology2
