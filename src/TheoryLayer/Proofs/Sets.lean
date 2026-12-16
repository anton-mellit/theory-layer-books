import Mathlib
import TheoryLayer.Books.Sets
import TheoryLayer.Proofs.Numbers

/-!
# Proofs for the book `TheoryLayer.Books.Sets`

Untrusted proof code. The book's notions are translated into Mathlib's: the book's `Bijective` is
`Function.Bijective`, `Elem S` is the subtype `{x // S x}`, `Pair A B` is `A × B`, an interval `{m, …, n}` of a model
of the integers with `n - m + 1 = k` is in bijection with `Fin k`, `HasSize N A n` says that `A` is finite and `n` is
its number of elements, and `IsFinite A` is Mathlib's `Finite A`. The claims of the book follow.
-/

noncomputable section

namespace TheoryLayer.Proofs.Sets

open TheoryLayer.Numbers (Arithmetic NumberSystem Integers)
open TheoryLayer.Sets (Subset Elem Interval HasSize IsFinite Pair)
open TheoryLayer.Proofs.Numbers

/-! ## The bridge to Mathlib -/

/-- The book's `Bijective` is Mathlib's `Function.Bijective`. -/
theorem bijective_iff {A B : Type} (f : A → B) : TheoryLayer.Sets.Bijective f ↔ Function.Bijective f :=
  ⟨fun h => ⟨fun _ _ hxy => h.1 _ _ hxy, h.2⟩, fun h => ⟨fun _ _ hxy => h.1 hxy, h.2⟩⟩

/-- The elements of a subset `S` are the elements of the subtype `{x // S x}`. -/
def elemEquiv {A : Type} (S : Subset A) : Elem S ≃ {x // S x} where
  toFun e := ⟨e.val, e.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The book's pairs are Mathlib's pairs. -/
def pairEquiv (A B : Type) : Pair A B ≃ A × B where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Membership in the book's interval, in Mathlib's notation. -/
theorem mem_interval (N : NumberSystem) (m n i : N.Z) : Interval N m n i ↔ m ≤ i ∧ i ≤ n := Iff.rfl

/-- The interval `{m, …, n}` with `n - m + 1 = k` is in bijection with `Fin k`. -/
noncomputable def intervalEquiv (N : NumberSystem) (m n : N.Z) (k : ℕ) (h : n - m + 1 = (k : N.Z)) :
    Elem (Interval N m n) ≃ Fin k :=
  have e : {x : N.Z // Interval N m n x} ≃ Set.Icc (intEquiv N.Z m) (intEquiv N.Z n) :=
    Equiv.subtypeEquiv (intEquiv N.Z).toEquiv (fun x => by
      rw [mem_interval, Set.mem_Icc]
      exact and_congr (map_le_map_iff (intEquiv N.Z)).symm (map_le_map_iff (intEquiv N.Z)).symm)
  have hc : Fintype.card (Set.Icc (intEquiv N.Z m) (intEquiv N.Z n)) = k := by
    rw [← Set.toFinset_card, Set.toFinset_Icc, Int.card_Icc]
    have h2 : intEquiv N.Z n + 1 - intEquiv N.Z m = (k : ℤ) := by
      have h3 := congrArg (intEquiv N.Z) h
      rw [map_natCast, map_add, map_sub, map_one] at h3
      omega
    rw [h2, Int.toNat_natCast]
  ((elemEquiv _).trans e).trans (Fintype.equivFinOfCardEq hc)

/-- **Sizes and `Fin`.** `A` has size `n` if and only if `n` is a natural number `k` and `A` is in bijection with
`Fin k`. -/
theorem hasSize_iff (N : NumberSystem) (A : Type) (n : N.Z) :
    HasSize N A n ↔ ∃ k : ℕ, n = (k : N.Z) ∧ Nonempty (A ≃ Fin k) := by
  constructor
  · rintro ⟨h0, f, hf⟩
    obtain ⟨k, rfl⟩ := exists_natCast_of_nonneg n h0
    exact ⟨k, rfl, ⟨(Equiv.ofBijective f ((bijective_iff f).1 hf)).trans
      (intervalEquiv N 1 (k : N.Z) k (by ring))⟩⟩
  · rintro ⟨k, rfl, ⟨e⟩⟩
    have h0 : (0 : N.Z) ≤ (k : N.Z) := Nat.cast_nonneg k
    exact ⟨h0, e.trans (intervalEquiv N 1 (k : N.Z) k (by ring)).symm,
      (bijective_iff _).2 (Equiv.bijective _)⟩

/-- **Sizes and cardinality.** `A` has size `n` if and only if `A` is finite, in Mathlib's sense, and `n` is its
number of elements `Nat.card A`. -/
theorem hasSize_iff_card (N : NumberSystem) (A : Type) (n : N.Z) :
    HasSize N A n ↔ _root_.Finite A ∧ n = (Nat.card A : N.Z) := by
  rw [hasSize_iff]
  constructor
  · rintro ⟨k, rfl, ⟨e⟩⟩
    exact ⟨Finite.intro e, by rw [Nat.card_congr e, Nat.card_fin]⟩
  · rintro ⟨hfin, rfl⟩
    exact ⟨Nat.card A, rfl, ⟨Finite.equivFin A⟩⟩

/-- A finite type has size `Nat.card A` in every number system. -/
theorem hasSize_card (N : NumberSystem) (A : Type) [_root_.Finite A] : HasSize N A (Nat.card A : N.Z) :=
  (hasSize_iff_card N A _).2 ⟨inferInstance, rfl⟩

/-- **The book's finiteness is Mathlib's.** -/
theorem isFinite_iff_finite (A : Type) : IsFinite A ↔ _root_.Finite A :=
  ⟨fun ⟨N, n, h⟩ => ((hasSize_iff_card N A n).1 h).1,
    fun _ => ⟨mathlibNumberSystem, _, hasSize_card mathlibNumberSystem A⟩⟩

/-- The book's class `Finite` is Mathlib's `Finite`. -/
theorem finite_iff_finite (A : Type) : TheoryLayer.Sets.Finite A ↔ _root_.Finite A :=
  ⟨fun h => (isFinite_iff_finite A).1 h.isFinite, fun h => ⟨(isFinite_iff_finite A).2 h⟩⟩

/-! ## The claims -/

theorem compInjective : TheoryLayer.Sets.CompInjective :=
  fun _ _ _ f _ hf hg x y h => hf x y (hg (f x) (f y) h)

theorem compSurjective : TheoryLayer.Sets.CompSurjective := by
  intro _ _ _ f g hf hg z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, (congrArg g hx).trans hy⟩

theorem injectiveOfComp : TheoryLayer.Sets.InjectiveOfComp :=
  fun _ _ _ _ g h x y hxy => h x y (congrArg g hxy)

theorem surjectiveOfComp : TheoryLayer.Sets.SurjectiveOfComp := by
  intro _ _ _ f _ h z
  obtain ⟨x, hx⟩ := h z
  exact ⟨f x, hx⟩

theorem inverseExistsUnique : TheoryLayer.Sets.InverseExistsUnique := by
  intro _ _ f hf
  obtain ⟨hinj, hsurj⟩ := hf
  refine ⟨fun y => Classical.choose (hsurj y), ⟨fun x => ?_, fun y => Classical.choose_spec (hsurj y)⟩, ?_⟩
  · exact hinj _ _ (Classical.choose_spec (hsurj (f x)))
  · intro g' hg'
    funext y
    exact hinj _ _ ((hg'.2 y).trans (Classical.choose_spec (hsurj y)).symm)

theorem sizeExistsUnique : TheoryLayer.Sets.SizeExistsUnique := fun N A h =>
  haveI := (isFinite_iff_finite A).1 h
  ⟨_, hasSize_card N A, fun n' h' =>
    ((hasSize_iff_card N A n').1 h').2.trans ((hasSize_iff_card N A _).1 (hasSize_card N A)).2.symm⟩

theorem intervalSize : TheoryLayer.Sets.IntervalSize := by
  intro N m n h
  have h' : m ≤ n + 1 := h
  obtain ⟨k, hk⟩ := exists_natCast_of_nonneg (n - m + 1) (by linarith)
  exact (hasSize_iff N _ _).2 ⟨k, hk, ⟨intervalEquiv N m n k hk⟩⟩

theorem subsetFinite : TheoryLayer.Sets.SubsetFinite := fun A S h =>
  haveI := (isFinite_iff_finite A).1 h
  (isFinite_iff_finite _).2 (Finite.of_equiv _ (elemEquiv S).symm)

theorem pairFinite : TheoryLayer.Sets.PairFinite := fun A B hA hB =>
  haveI := (isFinite_iff_finite A).1 hA
  haveI := (isFinite_iff_finite B).1 hB
  (isFinite_iff_finite _).2 (Finite.of_equiv _ (pairEquiv A B).symm)

theorem unionFinite : TheoryLayer.Sets.UnionFinite := by
  intro A S T hS hT
  have hS' : {x | S x}.Finite := Finite.of_equiv _ (elemEquiv S) (h := (isFinite_iff_finite _).1 hS)
  have hT' : {x | T x}.Finite := Finite.of_equiv _ (elemEquiv T) (h := (isFinite_iff_finite _).1 hT)
  have hU : _root_.Finite {x // TheoryLayer.Sets.union S T x} := hS'.union hT'
  exact (isFinite_iff_finite _).2 (Finite.of_equiv _ (elemEquiv (TheoryLayer.Sets.union S T)).symm)

theorem piFinite : TheoryLayer.Sets.PiFinite := by
  intro V I hV hI
  have := (isFinite_iff_finite V).1 hV
  have := fun v => (isFinite_iff_finite (I v)).1 (hI v)
  exact (isFinite_iff_finite _).2 Pi.finite

/-- The claims of the book `TheoryLayer.Books.Sets`. -/
theorem claims : TheoryLayer.Sets.Claims where
  compInjective := compInjective
  compSurjective := compSurjective
  injectiveOfComp := injectiveOfComp
  surjectiveOfComp := surjectiveOfComp
  inverseExistsUnique := inverseExistsUnique
  sizeExistsUnique := sizeExistsUnique
  intervalSize := intervalSize
  subsetFinite := subsetFinite
  pairFinite := pairFinite
  unionFinite := unionFinite
  piFinite := piFinite

end TheoryLayer.Proofs.Sets
