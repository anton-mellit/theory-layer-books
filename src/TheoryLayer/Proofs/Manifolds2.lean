import Mathlib
import TheoryLayer.Proofs.Logic
import TheoryLayer.Books.Manifolds
import TheoryLayer.Proofs.Calculus
import TheoryLayer.Proofs.Manifolds1

/-!
# Proofs for the book `TheoryLayer.Books.Manifolds`

Untrusted proof code. The book assumes the claims of the books `Fields`, `Topology` and `Manifolds`; the assumptions
are provided from their proofs (the scoped instances `assumeFields`, `assumeTopology1` and `assumeManifolds1`).

General lemmas on spaces with functions:

* `isRegular_induced`, `isRegular_smooth`: the regular functions of `inducedFunctions S` and of `smoothFunctions N I`;
* `regular_id`, `regular_comp`: the identity and compositions of regular maps are regular;
* `regular_val`: the inclusion of a subset, with its induced functions, is a regular map;
* `regular_into`: a map into a subset, with its induced functions, is regular as soon as it is regular as a map into
  the ambient space;
* `regular_of_induced`: a regular function of a subset `S`, on an open subset `T` of the ambient space lying in `S`,
  is a regular function of the ambient space;
* `regular_iff_smooth`: a map from an open subset `W` of `ℝᴵ` to `ℝᴶ` is regular if and only if it is smooth;
* `chart_restrict`: a chart of `M` restricts to a chart of an open subset `U` of `M`.
-/

noncomputable section

namespace TheoryLayer.Proofs.Manifolds2

open TheoryLayer.Numbers (Arithmetic NumberSystem)
open TheoryLayer.Sets (Subset Elem Included)
open TheoryLayer.Topology (subsetSpace)
open TheoryLayer.Calculus (vectorSpace IsOpenInVectors IsSmoothFunction IsSmooth)
open TheoryLayer.Manifolds (Functions IsSheafOfFunctions SheafOfFunctions SpaceWithFunctions IsRegular restrict)
open TheoryLayer.Manifolds (inducedFunctions smoothFunctions IsRegularMap IsIsomorphism IsChart IsManifold)
open TheoryLayer.Proofs.Numbers
open TheoryLayer.Proofs.LinearAlgebra
open TheoryLayer.Proofs.Topology1 (toMathlib)
open TheoryLayer.Proofs.Topology2 (isOpen_subsetSpace toMathlib_subsetSpace)
open scoped TheoryLayer.Proofs.Topology2
open TheoryLayer.Proofs.Calculus
open TheoryLayer.Proofs.Manifolds1 (isSmoothFunction_restrict)
open scoped ContDiff _root_.Topology

/-- The assumption of the book `Manifolds`, from the proofs of the claims of the book `Manifolds`. -/
scoped instance assumeManifolds1 : TheoryLayer.Manifolds.Claims1 :=
  TheoryLayer.Proofs.Manifolds1.claims

/-! ## The regular functions of the book's spaces with functions -/

/-- The regular functions of a subset with its induced functions. -/
theorem isRegular_induced {N : NumberSystem} {M : Type} [TheoryLayer.Topology.TopologicalSpace M]
    [SpaceWithFunctions N M] (S : Subset M) (V : Subset (Elem S)) (g : Elem V → N.R) :
    @IsRegular N (Elem S) (subsetSpace S) (inducedFunctions S) V g ↔
      @TheoryLayer.Topology.IsOpen (Elem S) (subsetSpace S) V ∧
        ∀ x : Elem V, ∃ (U : Subset M) (f : Elem U → N.R),
          IsRegular N U f ∧ U x.val.val ∧ ∀ (y : Elem V) (hy : U y.val.val), g y = f ⟨y.val.val, hy⟩ :=
  TheoryLayer.Proofs.Logic.the_spec (assumeManifolds1.inducedExistsUnique N M S) V g

/-- The regular functions of `ℝᴵ` are the smooth functions. -/
theorem isRegular_smooth (N : NumberSystem) (I : Type) [TheoryLayer.Sets.Finite I] (U : Subset (I → N.R))
    (g : Elem U → N.R) :
    @IsRegular N (I → N.R) (vectorSpace N I) (smoothFunctions N I) U g ↔ IsSmoothFunction N U g :=
  TheoryLayer.Proofs.Logic.the_spec (assumeManifolds1.smoothExistsUnique N I) U g

/-! ## Topology -/

section Topology

variable {M M' : Type} [TheoryLayer.Topology.TopologicalSpace M] [TheoryLayer.Topology.TopologicalSpace M']

/-- The inclusion of a subset is continuous. -/
theorem continuous_val (S : Subset M) :
    @TheoryLayer.Topology.Continuous (Elem S) M (subsetSpace S) _ Elem.val :=
  (@TheoryLayer.Proofs.Topology2.continuousIntoSubset (Elem S) M (subsetSpace S) _ S (fun x => x)).1 fun _ h => h

/-- A map into a subset is continuous if it is continuous as a map into the ambient space. -/
theorem continuous_into (S : Subset M) (G : M' → Elem S)
    (h : TheoryLayer.Topology.Continuous fun x => (G x).val) :
    @TheoryLayer.Topology.Continuous M' (Elem S) _ (subsetSpace S) G :=
  (TheoryLayer.Proofs.Topology2.continuousIntoSubset M' M S G).2 h

/-- An open subset of an open subset is open in the ambient space. -/
theorem isOpen_push {S : Subset M} (hS : TheoryLayer.Topology.IsOpen S) {V : Subset (Elem S)}
    (hV : @TheoryLayer.Topology.IsOpen (Elem S) (subsetSpace S) V) :
    TheoryLayer.Topology.IsOpen (fun m => ∃ h : S m, V ⟨m, h⟩) := by
  obtain ⟨U0, hU0, rfl⟩ := (isOpen_subsetSpace S V).1 hV
  have : (fun m => ∃ h : S m, TheoryLayer.Sets.preimage Elem.val U0 (⟨m, h⟩ : Elem S)) =
      TheoryLayer.Sets.inter S U0 :=
    funext fun m => propext ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  rw [this]
  exact (TheoryLayer.Topology.TopologicalSpace.topology (X := M)).isTopology.inter S U0 hS hU0

/-- A subset of a Hausdorff space is Hausdorff. -/
theorem isHausdorff_subset (S : Subset M) (h : TheoryLayer.Topology.IsHausdorff M) :
    @TheoryLayer.Topology.IsHausdorff (Elem S) (subsetSpace S) := by
  rw [@TheoryLayer.Proofs.Topology1.isHausdorff_iff (Elem S) (subsetSpace S), toMathlib_subsetSpace]
  rw [TheoryLayer.Proofs.Topology1.isHausdorff_iff] at h
  let := toMathlib M
  let : _root_.TopologicalSpace (Elem S) := TopologicalSpace.induced Elem.val (toMathlib M)
  exact T2Space.of_injective_continuous (fun _ _ h => TheoryLayer.Proofs.Fields.Elem.ext' h) continuous_induced_dom

/-- The space `ℝᴵ` is Hausdorff. -/
theorem isHausdorff_vectors (N : NumberSystem) (I : Type) :
    @TheoryLayer.Topology.IsHausdorff (I → N.R) (vectorSpace N I) := by
  rw [@TheoryLayer.Proofs.Topology1.isHausdorff_iff _ (vectorSpace N I), toMathlib_vectorSpace]
  let : _root_.TopologicalSpace (I → N.R) := TopologicalSpace.induced (toReal N) inferInstance
  exact T2Space.of_injective_continuous (toReal_injective N) continuous_induced_dom

end Topology

/-! ## Regular maps -/

section Regular

variable (N : NumberSystem) {M M' M'' : Type}
  [TheoryLayer.Topology.TopologicalSpace M] [SpaceWithFunctions N M]
  [TheoryLayer.Topology.TopologicalSpace M'] [SpaceWithFunctions N M']
  [TheoryLayer.Topology.TopologicalSpace M''] [SpaceWithFunctions N M'']

omit [SpaceWithFunctions N M'] [TheoryLayer.Topology.TopologicalSpace M'] [SpaceWithFunctions N M'']
  [TheoryLayer.Topology.TopologicalSpace M''] in
/-- The regular functions of a space with functions form a sheaf of functions. -/
theorem isSheaf : IsSheafOfFunctions N (fun (U : Subset M) (f : Elem U → N.R) => IsRegular N U f) :=
  (SpaceWithFunctions.sheaf (N := N) (M := M)).isSheafOfFunctions

omit [SpaceWithFunctions N M'] [TheoryLayer.Topology.TopologicalSpace M'] [SpaceWithFunctions N M'']
  [TheoryLayer.Topology.TopologicalSpace M''] in
theorem isRegular_of_eq {U : Subset M} (f₁ f₂ : Elem U → N.R) (e : f₁ = f₂) (h : IsRegular N U f₂) :
    IsRegular N U f₁ := e ▸ h

omit [SpaceWithFunctions N M'] [TheoryLayer.Topology.TopologicalSpace M'] [SpaceWithFunctions N M'']
  [TheoryLayer.Topology.TopologicalSpace M''] in
/-- The identity map is regular. -/
theorem regular_id : IsRegularMap N (fun x : M => x) := ⟨fun _ h => h, fun _ _ hg => hg⟩

/-- The composition of regular maps is regular. -/
theorem regular_comp {F : M → M'} {G : M' → M''} (hF : IsRegularMap N F) (hG : IsRegularMap N G) :
    IsRegularMap N (fun x => G (F x)) :=
  ⟨fun U hU => hF.1 _ (hG.1 U hU), fun V g hg => hF.2 _ _ (hG.2 V g hg)⟩

omit [SpaceWithFunctions N M'] [TheoryLayer.Topology.TopologicalSpace M'] [SpaceWithFunctions N M'']
  [TheoryLayer.Topology.TopologicalSpace M''] in
/-- The inclusion of a subset, with its induced functions, is a regular map. -/
theorem regular_val (S : Subset M) :
    let := subsetSpace S
    let : SpaceWithFunctions N (Elem S) := inducedFunctions S
    IsRegularMap N (Elem.val : Elem S → M) :=
  ⟨continuous_val S, fun V g hg => (isRegular_induced S _ _).2
    ⟨continuous_val S V ((isSheaf N).isOpen V g hg), fun x => ⟨V, g, hg, x.mem, fun _ _ => rfl⟩⟩⟩

omit [SpaceWithFunctions N M''] [TheoryLayer.Topology.TopologicalSpace M''] in
/-- A map into a subset, with its induced functions, is regular if it is regular as a map into the ambient space. -/
theorem regular_into (S : Subset M) (G : M' → Elem S) (h : IsRegularMap N (fun x => (G x).val)) :
    let := subsetSpace S
    let : SpaceWithFunctions N (Elem S) := inducedFunctions S
    IsRegularMap N G := by
  have hG : @TheoryLayer.Topology.Continuous M' (Elem S) _ (subsetSpace S) G := continuous_into S G h.1
  refine ⟨hG, fun V g hg => ?_⟩
  obtain ⟨hV, hloc⟩ := (isRegular_induced S V g).1 hg
  have hτ := (TheoryLayer.Topology.TopologicalSpace.topology (X := M')).isTopology
  refine (isSheaf (M := M') N).glue _ _ (hG V hV) fun x => ?_
  obtain ⟨U, f, hf, hxU, hfg⟩ := hloc ⟨G x.val, x.mem⟩
  have hfreg := h.2 U f hf
  have hopen := hτ.inter _ _ (hG V hV) ((isSheaf (M := M') N).isOpen _ _ hfreg)
  refine ⟨_, fun m hm => hm.1, hopen, ⟨x.mem, hxU⟩, ?_⟩
  refine isRegular_of_eq N _ _ (funext fun y => ?_)
    ((isSheaf (M := M') N).restrict _ _ (fun m hm => hm.2) _ hopen hfreg)
  exact hfg ⟨G y.val, y.mem.1⟩ y.mem.2

omit [SpaceWithFunctions N M'] [TheoryLayer.Topology.TopologicalSpace M'] [SpaceWithFunctions N M'']
  [TheoryLayer.Topology.TopologicalSpace M''] in
/-- A regular function of a subset `S`, on an open subset `T` of the ambient space which lies in `S`, is a regular
function of the ambient space. -/
theorem regular_of_induced (S : Subset M) (V : Subset (Elem S)) (g : Elem V → N.R)
    (hg : @IsRegular N (Elem S) (subsetSpace S) (inducedFunctions S) V g) (T : Subset M)
    (hT : TheoryLayer.Topology.IsOpen T) (hTV : ∀ m, T m → ∃ h : S m, V ⟨m, h⟩) :
    IsRegular N T (fun m => g ⟨⟨m.val, (hTV m.val m.mem).choose⟩, (hTV m.val m.mem).choose_spec⟩) := by
  obtain ⟨-, hloc⟩ := (isRegular_induced S V g).1 hg
  have hτ := (TheoryLayer.Topology.TopologicalSpace.topology (X := M)).isTopology
  refine (isSheaf (M := M) N).glue _ _ hT fun m => ?_
  obtain ⟨U, f, hf, hxU, hfg⟩ := hloc ⟨⟨m.val, _⟩, (hTV m.val m.mem).choose_spec⟩
  have hopen := hτ.inter _ _ hT ((isSheaf (M := M) N).isOpen _ _ hf)
  refine ⟨_, fun _ h => h.1, hopen, ⟨m.mem, hxU⟩, ?_⟩
  refine isRegular_of_eq N _ _ (funext fun y => ?_)
    ((isSheaf (M := M) N).restrict U _ (fun _ h => h.2) f hopen hf)
  exact hfg ⟨⟨y.val, _⟩, (hTV y.val y.mem.1).choose_spec⟩ y.mem.2

end Regular

/-! ## Smooth functions -/

section Smooth

variable (N : NumberSystem) {I J : Type} [Fintype I] [Fintype J]

/-- A smooth function of a smooth map is a smooth function. -/
theorem smoothFunction_comp {U : Subset (I → N.R)} {V : Subset (J → N.R)} (f : Elem U → J → N.R)
    (g : Elem V → N.R) (h : ∀ x, V (f x)) (hf : IsSmooth N U f) (hg : IsSmoothFunction N V g) :
    IsSmoothFunction N U (fun x => g ⟨f x, h x⟩) := by
  obtain ⟨hU, hfc⟩ := (isSmooth_iff N U f).1 hf
  obtain ⟨hV, hgc⟩ := (isSmoothFunction_iff N V g).1 hg
  rw [isSmoothFunction_iff]
  have hmaps : Set.MapsTo (realMap N U f) (realSet N U) (realSet N V) := by
    intro x' hx'
    obtain ⟨x, rfl⟩ := exists_elem N hx'
    rw [realMap_toReal]
    simpa using h x
  refine ⟨hU, (hgc.comp hfc hmaps).congr fun x' hx' => ?_⟩
  obtain ⟨x, rfl⟩ := exists_elem N hx'
  show realFun N U _ (toReal N x.val) = realFun N V g (realMap N U f (toReal N x.val))
  rw [realFun_toReal, realMap_toReal]
  exact (realFun_toReal N V g ⟨f x, h x⟩).symm

omit [Fintype I] in
/-- A coordinate is a smooth function on `ℝᴶ`. -/
theorem coordinate_smooth (j : J) :
    IsSmoothFunction N (TheoryLayer.Sets.univ : Subset (J → N.R)) (fun y => y.val j) := by
  rw [isSmoothFunction_iff]
  have : realSet N (TheoryLayer.Sets.univ : Subset (J → N.R)) = Set.univ := Set.eq_univ_of_forall fun _ => trivial
  rw [this]
  have h : ContDiffOn ℝ ∞ (fun x : J → ℝ => x j) Set.univ := 
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).contDiff.contDiffOn
  refine ⟨isOpen_univ, h.congr fun x _ => ?_⟩
  rw [realFun_of_mem N _ _ trivial]
  exact (realEquiv N.R).apply_symm_apply (x j)

end Smooth

/-- **A map from an open subset `W` of `ℝᴵ` to `ℝᴶ` is regular if and only if it is smooth.** -/
theorem regular_iff_smooth (N : NumberSystem) (I J : Type) [TheoryLayer.Sets.Finite I] [TheoryLayer.Sets.Finite J]
    (W : Subset (I → N.R)) (hW : IsOpenInVectors N W) (H : Elem W → J → N.R) :
    @IsRegularMap N (Elem W) (J → N.R) (@subsetSpace _ _ (vectorSpace N I) W)
      (@inducedFunctions _ N _ (vectorSpace N I) (smoothFunctions N I) W) (vectorSpace N J)
      (smoothFunctions N J) H ↔ IsSmooth N W H := by
  have := finite_of_finite I
  have := finite_of_finite J
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let τI := vectorSpace N I
  let 𝒪I : SpaceWithFunctions N (I → N.R) := smoothFunctions N I
  constructor
  · intro hH
    refine ⟨hW, fun j => ?_⟩
    have hc := (isRegular_smooth N J _ _).2 (coordinate_smooth N j)
    have h1 := hH.2 _ _ hc
    have h2 := regular_of_induced N W _ _ h1 W hW (fun m hm => ⟨hm, trivial⟩)
    exact (isRegular_smooth N I W _).1 h2
  · intro hH
    have hHc : @TheoryLayer.Topology.Continuous (Elem W) (J → N.R) (subsetSpace W) (vectorSpace N J) H :=
      TheoryLayer.Proofs.Calculus.smoothContinuous N I J W H hH
    refine ⟨hHc, fun V g hg => ?_⟩
    have hgs := (isRegular_smooth N J V g).1 hg
    have hpre := hHc V hgs.1
    have hT := isOpen_push hW hpre
    refine (isRegular_induced W _ _).2 ⟨hpre, fun x => ?_⟩
    refine ⟨fun m => ∃ h : W m, V (H ⟨m, h⟩), fun m => g ⟨H ⟨m.val, m.mem.choose⟩, m.mem.choose_spec⟩,
      (isRegular_smooth N I _ _).2 ?_, ⟨x.val.mem, x.mem⟩, fun y hy => rfl⟩
    exact smoothFunction_comp N (fun m : Elem fun m => ∃ h : W m, V (H ⟨m, h⟩) => H ⟨m.val, m.mem.choose⟩) g
      (fun m => m.mem.choose_spec)
      ⟨hT, fun j => isSmoothFunction_restrict N (fun m hm => hm.choose) hT _ (hH.2 j)⟩ hgs

/-! ## Charts on open subsets -/

/-- A chart of `M`, restricted to an open subset `U` of `M`, is a chart of `U`. -/
theorem chart_restrict (N : NumberSystem) {M : Type} [TheoryLayer.Topology.TopologicalSpace M]
    [SpaceWithFunctions N M] (U : Subset M) (hU : TheoryLayer.Topology.IsOpen U) {I : Type}
    [TheoryLayer.Sets.Finite I] (U₁ : Subset M) (W : Subset (I → N.R)) (φ : Elem U₁ → Elem W)
    (h : IsChart N U₁ W φ) :
    ∃ (U₂ : Subset (Elem U)) (W₂ : Subset (I → N.R)) (ψ : Elem U₂ → Elem W₂),
      U₂ = TheoryLayer.Sets.preimage Elem.val U₁ ∧
        @IsChart _ N (Elem U) (subsetSpace U) (inducedFunctions U) I _ U₂ W₂ ψ := by
  obtain ⟨hU₁, hW, hφreg, G, ⟨hGφ, hφG⟩, hGreg⟩ := h
  let τU := subsetSpace U
  let 𝒪U : SpaceWithFunctions N (Elem U) := inducedFunctions U
  let τU₁ := subsetSpace U₁
  let 𝒪U₁ : SpaceWithFunctions N (Elem U₁) := inducedFunctions U₁
  let τI := vectorSpace N I
  let 𝒪I : SpaceWithFunctions N (I → N.R) := smoothFunctions N I
  let τW := subsetSpace W
  let 𝒪W : SpaceWithFunctions N (Elem W) := inducedFunctions W
  let U₂ : Subset (Elem U) := fun e => U₁ e.val
  let W₂ : Subset (I → N.R) := fun w => ∃ hw : W w, U (G ⟨w, hw⟩).val
  let τU₂ := subsetSpace U₂
  let 𝒪U₂ : SpaceWithFunctions N (Elem U₂) := inducedFunctions U₂
  let τW₂ := subsetSpace W₂
  let 𝒪W₂ : SpaceWithFunctions N (Elem W₂) := inducedFunctions W₂
  let ι : Elem U₂ → Elem U₁ := fun u => ⟨u.val.val, u.mem⟩
  have hι : IsRegularMap N ι :=
    regular_into N U₁ ι (regular_comp N (F := Elem.val) (G := Elem.val) (regular_val N U₂) (regular_val N U))
  let ι' : Elem W₂ → Elem W := fun w => ⟨w.val, w.mem.choose⟩
  have hι' : IsRegularMap N ι' := regular_into N W ι' (regular_val N W₂)
  have hφι : ∀ u : Elem U₂, W₂ (φ (ι u)).val := fun u => ⟨(φ (ι u)).mem, by
    show U (G (φ (ι u))).val
    rw [hGφ]
    exact u.val.mem⟩
  let ψ : Elem U₂ → Elem W₂ := fun u => ⟨(φ (ι u)).val, hφι u⟩
  let ψ' : Elem W₂ → Elem U₂ := fun w => ⟨⟨(G (ι' w)).val, w.mem.choose_spec⟩, (G (ι' w)).mem⟩
  have hψ : IsRegularMap N ψ :=
    regular_into N W₂ ψ (regular_comp N (F := fun u => φ (ι u)) (G := Elem.val)
      (regular_comp N (F := ι) (G := φ) hι hφreg) (regular_val N W))
  have hψ' : IsRegularMap N ψ' :=
    regular_into N U₂ ψ' (regular_into N U _ (regular_comp N (F := fun w => G (ι' w)) (G := Elem.val)
      (regular_comp N (F := ι') (G := G) hι' hGreg) (regular_val N U₁)))
  have hW₂ : IsOpenInVectors N W₂ :=
    isOpen_push (S := W) hW (V := fun w => U (G w).val) (hGreg.1 _ (continuous_val U₁ U hU))
  have hU₂ : TheoryLayer.Topology.IsOpen U₂ := continuous_val U U₁ hU₁
  refine ⟨U₂, W₂, ψ, rfl, hU₂, hW₂, hψ, ψ', ⟨fun u => ?_, fun w => ?_⟩, hψ'⟩
  · apply TheoryLayer.Proofs.Fields.Elem.ext'
    apply TheoryLayer.Proofs.Fields.Elem.ext'
    show (G (φ (ι u))).val = u.val.val
    rw [hGφ]
  · apply TheoryLayer.Proofs.Fields.Elem.ext'
    show (φ (G (ι' w))).val = w.val
    rw [hφG]

/-! ## The claims -/

theorem openInVectorsIsManifold : TheoryLayer.Manifolds.OpenInVectorsIsManifold := by
  intro N I _ W hW τI 𝒪I τW 𝒪W
  refine ⟨isHausdorff_subset W (isHausdorff_vectors N I), fun x => ?_⟩
  refine ⟨TheoryLayer.Sets.univ, I, inferInstance, W, fun u => u.val, trivial, ?_, hW, ?_⟩
  · exact (TheoryLayer.Topology.TopologicalSpace.topology (X := Elem W)).isTopology.univ
  · exact ⟨regular_val N TheoryLayer.Sets.univ, fun w => ⟨w, trivial⟩, ⟨fun _ => rfl, fun _ => rfl⟩,
      regular_into N TheoryLayer.Sets.univ _ (regular_id N)⟩

theorem openSubsetIsManifold : TheoryLayer.Manifolds.OpenSubsetIsManifold := by
  intro N M _ _ hM U hU τU 𝒪U
  refine ⟨isHausdorff_subset U hM.isManifold.1, fun x => ?_⟩
  obtain ⟨U₁, I, hI, W, φ, hx, hch⟩ := hM.isManifold.2 x.val
  obtain ⟨U₂, W₂, ψ, rfl, hψ⟩ := chart_restrict N U hU U₁ W φ hch
  exact ⟨_, I, hI, W₂, ψ, hx, hψ⟩

theorem regularIffSmooth : TheoryLayer.Manifolds.RegularIffSmooth := by
  intro N I J _ _ W W' F hW τI 𝒪I τW 𝒪W τJ 𝒪J τW' 𝒪W'
  exact Iff.trans
    ⟨fun h => regular_comp N (F := F) (G := Elem.val) h (regular_val N W'), fun h => regular_into N W' F h⟩
    (regular_iff_smooth N I J W hW _)

/-- The claims of the book `TheoryLayer.Books.Manifolds`. -/
theorem compRegular : TheoryLayer.Manifolds.CompRegular :=
  fun N _ _ _ _ _ _ _ _ _ F G hF hG =>
    ⟨TheoryLayer.Proofs.Topology1.compContinuous _ _ _ F G hF.1 hG.1, fun V g hg => hF.2 _ _ (hG.2 V g hg)⟩

theorem claims : TheoryLayer.Manifolds.Claims where
  manifolds1 := assumeManifolds1
  compRegular := compRegular
  openInVectorsIsManifold := openInVectorsIsManifold
  openSubsetIsManifold := openSubsetIsManifold
  regularIffSmooth := regularIffSmooth

end TheoryLayer.Proofs.Manifolds2
