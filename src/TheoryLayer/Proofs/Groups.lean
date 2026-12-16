import TheoryLayer.Books.Groups

/-!
# Proofs for the book `TheoryLayer.Books.Groups`

Untrusted proof code. It uses no Mathlib.
-/

noncomputable section

namespace TheoryLayer.Proofs.Groups

open TheoryLayer.Sets (Subset Elem)
open TheoryLayer.Groups (Group IsGroup IsHomomorphism IsSubgroup)

/-- Two elements of a subset are equal if they are equal as elements of the ambient type. -/
theorem elem_ext {A : Type} {S : Subset A} (x y : Elem S) (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Two group structures with the same product are equal. -/
theorem group_ext {G : Type} (G₁ G₂ : Group G) (h : ∀ a b, G₁.mul a b = G₂.mul a b) : G₁ = G₂ := by
  obtain ⟨one₁, mul₁, inv₁, h₁⟩ := G₁
  obtain ⟨one₂, mul₂, inv₂, h₂⟩ := G₂
  have hmul : mul₁ = mul₂ := funext fun a => funext fun b => h a b
  subst hmul
  have hone : one₁ = one₂ := (h₂.mul_one one₁).symm.trans (h₁.one_mul one₂)
  subst hone
  have hinv : inv₁ = inv₂ := funext fun a =>
    calc inv₁ a = mul₁ (inv₁ a) one₁ := (h₁.mul_one _).symm
      _ = mul₁ (inv₁ a) (mul₁ a (inv₂ a)) := by rw [h₂.mul_inv]
      _ = mul₁ (mul₁ (inv₁ a) a) (inv₂ a) := (h₁.mul_assoc _ _ _).symm
      _ = mul₁ one₁ (inv₂ a) := by rw [h₁.inv_mul]
      _ = inv₂ a := h₁.one_mul _
  subst hinv
  rfl

/-- In a group, an element `a` with `a ∙ a = a` is the unit. -/
theorem eq_one_of_mul_self {G : Type} [Group G] (a : G) (h : Group.mul a a = a) : a = Group.one :=
  calc a = Group.mul Group.one a := (Group.isGroup.one_mul a).symm
    _ = Group.mul (Group.mul (Group.inv a) a) a := by rw [Group.isGroup.inv_mul a]
    _ = Group.mul (Group.inv a) (Group.mul a a) := Group.isGroup.mul_assoc _ _ _
    _ = Group.mul (Group.inv a) a := by rw [h]
    _ = Group.one := Group.isGroup.inv_mul a

theorem compHomomorphism : TheoryLayer.Groups.CompHomomorphism :=
  fun _ _ _ _ _ _ f f' hf hf' g h => (congrArg f' (hf g h)).trans (hf' (f g) (f h))

theorem homomorphismOne : TheoryLayer.Groups.HomomorphismOne := by
  intro G H _ _ f hf
  apply eq_one_of_mul_self
  have h := hf Group.one Group.one
  rw [Group.isGroup.one_mul] at h
  exact h.symm

/-- A subgroup with the operations of the ambient group. -/
@[reducible] def subgroup {G : Type} [Group G] (S : Subset G) (h : IsSubgroup S) : Group (Elem S) where
  one := ⟨Group.one, h.one_mem⟩
  mul a b := ⟨Group.mul a.val b.val, h.mul_mem _ _ a.mem b.mem⟩
  inv a := ⟨Group.inv a.val, h.inv_mem _ a.mem⟩
  isGroup :=
    { mul_assoc := fun a b c => elem_ext _ _ (Group.isGroup.mul_assoc a.val b.val c.val)
      one_mul := fun a => elem_ext _ _ (Group.isGroup.one_mul a.val)
      mul_one := fun a => elem_ext _ _ (Group.isGroup.mul_one a.val)
      inv_mul := fun a => elem_ext _ _ (Group.isGroup.inv_mul a.val)
      mul_inv := fun a => elem_ext _ _ (Group.isGroup.mul_inv a.val) }

theorem subgroupExistsUnique : TheoryLayer.Groups.SubgroupExistsUnique := by
  intro G _ S h
  refine ⟨subgroup S h, fun _ _ => rfl, fun H' hH' => ?_⟩
  exact group_ext _ _ fun a b => elem_ext _ _ (hH' a b)

/-- The claims of the book `TheoryLayer.Books.Groups`. -/
theorem claims : TheoryLayer.Groups.Claims where
  compHomomorphism := compHomomorphism
  homomorphismOne := homomorphismOne
  subgroupExistsUnique := subgroupExistsUnique

end TheoryLayer.Proofs.Groups
