import Mathlib
import TheoryLayer.Books.Topology
import TheoryLayer.Proofs.Sets
import TheoryLayer.Proofs.Fields

/-!
# Proofs for the book `TheoryLayer.Books.Topology`

Untrusted proof code. Two topologies of the book with the same open subsets are equal, so a statement "there is
exactly one topology such that a subset is open if and only if `P`" holds as soon as the subsets with `P` form a
topology; this gives the first four claims. A topological space of the book is made a topological space of Mathlib
with the same open subsets (`toMathlib`), and the book's continuous maps, compact spaces and Hausdorff spaces are
Mathlib's (`continuous_iff`, `isCompact_iff`, `isHausdorff_iff`); the last claim follows from Mathlib.
-/

noncomputable section

namespace TheoryLayer.Proofs.Topology1

open TheoryLayer.Numbers (Arithmetic Reals)
open TheoryLayer.Sets (Subset Elem IsFinite Included)
open TheoryLayer.Topology (IsTopology Topology)
open TheoryLayer.Proofs.Numbers

/-! ## Uniqueness of a topology with given open subsets -/

/-- Two topologies with the same open subsets are equal. -/
theorem topology_ext {X : Type} {τ σ : Topology X} (h : ∀ U, τ.isOpen U ↔ σ.isOpen U) : τ = σ := by
  obtain ⟨T, hT⟩ := τ
  obtain ⟨T', hT'⟩ := σ
  have : T = T' := funext fun U => propext (h U)
  subst this
  rfl

/-- If the subsets with the property `P` form a topology, there is exactly one topology whose open subsets are the
subsets with the property `P`. -/
theorem existsUnique_topology {X : Type} (P : Subset (Subset X)) (hP : IsTopology P) :
    TheoryLayer.Logic.ExistsUnique fun τ : Topology X => ∀ U, τ.isOpen U ↔ P U :=
  ⟨⟨P, hP⟩, fun _ => Iff.rfl, fun _ hσ => topology_ext hσ⟩

/-! ## The bridge to Mathlib -/

section Bridge

/-- **A topological space of the book as a topological space of Mathlib**, with the same open subsets. -/
@[reducible] def toMathlib (X : Type) [TheoryLayer.Topology.TopologicalSpace X] : _root_.TopologicalSpace X where
  IsOpen s := TheoryLayer.Topology.IsOpen (fun x => x ∈ s)
  isOpen_univ := (TheoryLayer.Topology.TopologicalSpace.topology (X := X)).isTopology.univ
  isOpen_inter _ _ hs ht :=
    (TheoryLayer.Topology.TopologicalSpace.topology (X := X)).isTopology.inter _ _ hs ht
  isOpen_sUnion s hs :=
    (TheoryLayer.Topology.TopologicalSpace.topology (X := X)).isTopology.unionOf (fun U => s U) hs

/-- **A topological space of Mathlib as a topological space of the book**, with the same open subsets. -/
@[reducible] def ofMathlib (X : Type) [_root_.TopologicalSpace X] : TheoryLayer.Topology.TopologicalSpace X where
  topology :=
    { isOpen := fun U => _root_.IsOpen {x | U x}
      isTopology :=
        { univ := isOpen_univ
          inter := fun _ _ hU hV => _root_.IsOpen.inter hU hV
          unionOf := fun F hF => isOpen_sUnion (s := {U | F U}) hF } }

variable {X Y : Type} [TheoryLayer.Topology.TopologicalSpace X] [TheoryLayer.Topology.TopologicalSpace Y]

/-- The book's open subsets are Mathlib's. -/
theorem isOpen_iff (U : Subset X) : TheoryLayer.Topology.IsOpen U ↔ @_root_.IsOpen X (toMathlib X) {x | U x} :=
  Iff.rfl

/-- Mathlib's open subsets are the book's. -/
theorem isOpen_iff' (s : Set X) : @_root_.IsOpen X (toMathlib X) s ↔ TheoryLayer.Topology.IsOpen (fun x => x ∈ s) :=
  Iff.rfl

/-- The book's closed subsets are Mathlib's. -/
theorem isClosed_iff (S : Subset X) :
    TheoryLayer.Topology.IsClosed S ↔ @_root_.IsClosed X (toMathlib X) {x | S x} :=
  ⟨fun h => @IsClosed.mk X (toMathlib X) _ h, fun h => (@isOpen_compl_iff X {x | S x} (toMathlib X)).2 h⟩

/-- Going from Mathlib to the book and back gives the same topological space. -/
theorem toMathlib_ofMathlib (X : Type) [t : _root_.TopologicalSpace X] :
    @toMathlib X (ofMathlib X) = t := by
  ext s; exact Iff.rfl

/-- The book's continuous maps are Mathlib's. -/
theorem continuous_iff (f : X → Y) :
    TheoryLayer.Topology.Continuous f ↔ @_root_.Continuous X Y (toMathlib X) (toMathlib Y) f := by
  let := toMathlib X
  let := toMathlib Y
  exact ⟨fun h => ⟨fun s hs => h _ hs⟩, fun h U hU => h.isOpen_preimage {y | U y} hU⟩

/-- The book's homeomorphisms are the maps of Mathlib's homeomorphisms. -/
theorem isHomeomorphism_iff (f : X → Y) :
    TheoryLayer.Topology.IsHomeomorphism f ↔
      ∃ e : @Homeomorph X Y (toMathlib X) (toMathlib Y), ⇑e = f := by
  let := toMathlib X
  let := toMathlib Y
  constructor
  · rintro ⟨hf, g, ⟨hgf, hfg⟩, hg⟩
    exact ⟨⟨⟨f, g, hgf, hfg⟩, (continuous_iff f).1 hf, (continuous_iff g).1 hg⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨(continuous_iff _).2 e.continuous, e.symm, ⟨e.symm_apply_apply, e.apply_symm_apply⟩,
      (continuous_iff _).2 e.symm.continuous⟩

/-- The book's Hausdorff spaces are Mathlib's. -/
theorem isHausdorff_iff : TheoryLayer.Topology.IsHausdorff X ↔ @T2Space X (toMathlib X) := by
  let := toMathlib X
  rw [t2Space_iff]
  constructor
  · intro h x y hxy
    obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := h x y hxy
    exact ⟨{z | U z}, {z | V z}, hU, hV, hx, hy, Set.disjoint_left.2 fun z hzU hzV => hd z ⟨hzU, hzV⟩⟩
  · intro h x y hxy
    obtain ⟨u, v, hu, hv, hx, hy, hd⟩ := h hxy
    exact ⟨fun z => z ∈ u, fun z => z ∈ v, hu, hv, hx, hy, fun z hz => Set.disjoint_left.1 hd hz.1 hz.2⟩

/-- The book's compact spaces are Mathlib's. -/
theorem isCompact_iff : TheoryLayer.Topology.IsCompact X ↔ @CompactSpace X (toMathlib X) := by
  classical
  let := toMathlib X
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  constructor
  · intro h ι U hU hcov
    obtain ⟨G, hGF, hG, hGcov⟩ := h (fun V => ∃ i, U i = V) (by rintro _ ⟨i, rfl⟩; exact hU i) (fun x => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ x))
      exact ⟨U i, ⟨i, rfl⟩, hi⟩)
    have : _root_.Finite (Elem G) := (TheoryLayer.Proofs.Sets.isFinite_iff_finite _).1 hG
    have : Fintype (Elem G) := Fintype.ofFinite _
    choose idx hidx using fun g : Elem G => hGF g.val g.mem
    refine ⟨Finset.univ.image idx, fun x _ => ?_⟩
    obtain ⟨V, hV, hx⟩ := hGcov x
    refine Set.mem_iUnion₂.2 ⟨idx ⟨V, hV⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [hidx ⟨V, hV⟩]
    exact hx
  · intro h F hF hcov
    obtain ⟨t, ht⟩ := h (fun i : {V : Set X // F V} => i.1) (fun i => hF _ i.2) (fun x _ => by
      obtain ⟨V, hV, hx⟩ := hcov x
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hx⟩)
    refine ⟨fun V => ∃ i ∈ t, i.1 = V, ?_, ?_, fun x => ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact i.2
    · have hfin : (Subtype.val '' (t : Set {V : Set X // F V})).Finite := t.finite_toSet.image _
      exact (TheoryLayer.Proofs.Sets.isFinite_iff_finite _).2
        (@Finite.of_equiv _ _ hfin (TheoryLayer.Proofs.Sets.elemEquiv _).symm)
    · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
      exact ⟨i.1, ⟨i, hi, rfl⟩, hx⟩

end Bridge

/-! ## The claims -/

theorem generatedExistsUnique : TheoryLayer.Topology.GeneratedExistsUnique := by
  intro X B
  refine existsUnique_topology
    (fun U => ∀ T : Subset (Subset X), IsTopology T → (∀ V, B V → T V) → T U) ?_
  exact
    { univ := fun T hT _ => hT.univ
      inter := fun U V hU hV T hT hB => hT.inter U V (hU T hT hB) (hV T hT hB)
      unionOf := fun F hF T hT hB => hT.unionOf F fun U hU => hF U hU T hT hB }

theorem subsetExistsUnique : TheoryLayer.Topology.SubsetExistsUnique := by
  intro X _ S
  have hτ := (TheoryLayer.Topology.TopologicalSpace.topology (X := X)).isTopology
  refine existsUnique_topology (fun V : Subset (Elem S) => ∃ U : Subset X,
    TheoryLayer.Topology.IsOpen U ∧ V = TheoryLayer.Sets.preimage Elem.val U) ?_
  refine ⟨⟨_, hτ.univ, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
    exact ⟨_, hτ.inter U V hU hV, rfl⟩
  · intro F hF
    refine ⟨TheoryLayer.Sets.unionOf fun U =>
        TheoryLayer.Topology.IsOpen U ∧ F (TheoryLayer.Sets.preimage Elem.val U),
      hτ.unionOf _ fun U hU => hU.1, ?_⟩
    funext e
    apply propext
    constructor
    · rintro ⟨V, hV, he⟩
      obtain ⟨U, hU, rfl⟩ := hF V hV
      exact ⟨U, ⟨hU, hV⟩, he⟩
    · rintro ⟨U, ⟨_, hUF⟩, he⟩
      exact ⟨_, hUF, he⟩

theorem realsExistsUnique : TheoryLayer.Topology.RealsExistsUnique := by
  intro R _
  refine existsUnique_topology (fun U : Subset R => ∀ x, U x → ∃ a b : R,
    TheoryLayer.Numbers.Order.lt a x ∧ TheoryLayer.Numbers.Order.lt x b ∧
      ∀ y, TheoryLayer.Numbers.Order.lt a y → TheoryLayer.Numbers.Order.lt y b → U y) ?_
  refine ⟨fun x _ => ?_, ?_, ?_⟩
  · have h1 : x - 1 < x := sub_one_lt x
    have h2 : x < x + 1 := lt_add_one x
    exact ⟨x - 1, x + 1, h1, h2, fun _ _ _ => trivial⟩
  · intro U V hU hV x hx
    obtain ⟨a, b, ha, hb, hab⟩ := hU x hx.1
    obtain ⟨c, d, hc, hd, hcd⟩ := hV x hx.2
    have h1 : max a c < x := max_lt ha hc
    have h2 : x < min b d := lt_min hb hd
    refine ⟨max a c, min b d, h1, h2, fun y hy1 hy2 => ?_⟩
    have hy1' : max a c < y := hy1
    have hy2' : y < min b d := hy2
    exact ⟨hab y (max_lt_iff.1 hy1').1 (lt_min_iff.1 hy2').1, hcd y (max_lt_iff.1 hy1').2 (lt_min_iff.1 hy2').2⟩
  · rintro F hF x ⟨U, hU, hx⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hF U hU x hx
    exact ⟨a, b, ha, hb, fun y hy1 hy2 => ⟨U, hU, hab y hy1 hy2⟩⟩

theorem complexExistsUnique : TheoryLayer.Topology.ComplexExistsUnique := by
  intro R _
  refine existsUnique_topology (fun U : Subset (TheoryLayer.Numbers.Complex R) => ∀ z, U z → ∃ ε : R,
    TheoryLayer.Numbers.Order.lt Arithmetic.zero ε ∧ ∀ w : TheoryLayer.Numbers.Complex R,
      TheoryLayer.Numbers.Order.lt
        (TheoryLayer.Numbers.Complex.normSq (Arithmetic.add w (Arithmetic.neg z))) ε → U w) ?_
  refine ⟨fun z _ => ?_, ?_, ?_⟩
  · have h1 : (0 : R) < 1 := one_pos
    exact ⟨1, h1, fun _ _ => trivial⟩
  · intro U V hU hV z hz
    obtain ⟨a, ha, hUa⟩ := hU z hz.1
    obtain ⟨b, hb, hVb⟩ := hV z hz.2
    have h1 : (0 : R) < min a b := lt_min ha hb
    refine ⟨min a b, h1, fun w hw => ?_⟩
    have hw' : TheoryLayer.Numbers.Complex.normSq (Arithmetic.add w (Arithmetic.neg z)) < min a b := hw
    exact ⟨hUa w (lt_min_iff.1 hw').1, hVb w (lt_min_iff.1 hw').2⟩
  · rintro F hF z ⟨U, hU, hz⟩
    obtain ⟨ε, hε, h⟩ := hF U hU z hz
    exact ⟨ε, hε, fun w hw => ⟨U, hU, h w hw⟩⟩

theorem imageCompact : TheoryLayer.Topology.ImageCompact := by
  intro X Y _ _ f hf hsurj hX
  let := toMathlib X
  let := toMathlib Y
  have : CompactSpace X := isCompact_iff.1 hX
  exact isCompact_iff.2 (Function.Surjective.compactSpace (f := f) ((continuous_iff f).1 hf) hsurj)

/-- The claims of the book `TheoryLayer.Books.Topology`. -/
theorem idContinuous : TheoryLayer.Topology.IdContinuous := fun _ _ _ h => h

theorem compContinuous : TheoryLayer.Topology.CompContinuous :=
  fun _ _ _ _ _ _ _ _ hf hg U hU => hf _ (hg U hU)

theorem claims : TheoryLayer.Topology.Claims1 where
  idContinuous := idContinuous
  compContinuous := compContinuous
  generatedExistsUnique := generatedExistsUnique
  subsetExistsUnique := subsetExistsUnique
  realsExistsUnique := realsExistsUnique
  complexExistsUnique := complexExistsUnique
  imageCompact := imageCompact

end TheoryLayer.Proofs.Topology1
