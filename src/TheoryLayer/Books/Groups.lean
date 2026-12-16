import TheoryLayer.Books.Sets

/-!
# Book: groups

This book builds on the books `Logic` and `Sets` and imports nothing else. It uses no numbers.

* **Groups.** A group is a type with a unit `one`, a product `g ∙ h` and an inverse `g⁻¹` which satisfy the axioms of
  a group. One writes `variable {G : Type} [Group G]` for "let `G` be a group".
* **Homomorphisms**: maps `f` with `f (g ∙ h) = f g ∙ f h`.
* **Subgroups**: subsets containing the unit and closed under products and inverses.

The claims: compositions of homomorphisms are homomorphisms; a homomorphism maps the unit to the unit; and a
subgroup is a group with the product of the ambient group, in exactly one way.
-/

namespace TheoryLayer.Groups

open TheoryLayer.Logic
open TheoryLayer.Sets

/-! ## Groups -/

/-- The operations `one`, `mul`, `inv` on `G` satisfy the axioms of a group. -/
structure IsGroup {G : Type} (one : G) (mul : G → G → G) (inv : G → G) : Prop where
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- **A group**: a type with a unit `one`, a product `mul` and an inverse `inv` which satisfy `IsGroup`. One writes
`variable {G : Type} [Group G]` for "let `G` be a group". -/
class Group (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  isGroup : IsGroup one mul inv

/-- `g ∙ h` is the product in a group. -/
scoped infixl:70 " ∙ " => Group.mul

/-- `g⁻¹` is the inverse in a group. -/
scoped postfix:max "⁻¹" => Group.inv

/-- The unit of a group. -/
noncomputable abbrev one {G : Type} [Group G] : G := Group.one

/-! ## Homomorphisms -/

section

variable {G H : Type} [Group G] [Group H]

/-- **`f` is a homomorphism**: `f (g ∙ h) = f g ∙ f h`. -/
noncomputable def IsHomomorphism (f : G → H) : Prop := ∀ g h : G, f (g ∙ h) = f g ∙ f h

/-- **`f` is an isomorphism** of groups: it is a bijective homomorphism. -/
noncomputable def IsIsomorphism (f : G → H) : Prop := IsHomomorphism f ∧ Bijective f

end

/-! ## Subgroups -/

/-- **`S` is a subgroup**: it contains the unit and is closed under products and inverses. -/
structure IsSubgroup {G : Type} [Group G] (S : Subset G) : Prop where
  one_mem : one ∈ S
  mul_mem : ∀ g h, g ∈ S → h ∈ S → g ∙ h ∈ S
  inv_mem : ∀ g, g ∈ S → g⁻¹ ∈ S

/-! ## Claims -/

/-- The composition of homomorphisms is a homomorphism. -/
noncomputable def CompHomomorphism : Prop :=
  ∀ (G H K : Type) [Group G] [Group H] [Group K] (f : G → H) (f' : H → K),
    IsHomomorphism f → IsHomomorphism f' → IsHomomorphism (f' ∘ f)

/-- A homomorphism maps the unit to the unit. -/
noncomputable def HomomorphismOne : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (f : G → H), IsHomomorphism f → f one = one

/-- **A subgroup is a group**, in exactly one way: there is exactly one group structure on a subgroup `S` of `G`
whose product is the product of `G`. -/
noncomputable def SubgroupExistsUnique : Prop :=
  ∀ (G : Type) [Group G] (S : Subset G), IsSubgroup S →
    ∃! H : Group (Elem S), ∀ g h : Elem S, (H.mul g h).val = g.val ∙ h.val

/-- What this book claims and does not prove. -/
class Claims : Prop where
  compHomomorphism : CompHomomorphism
  homomorphismOne : HomomorphismOne
  subgroupExistsUnique : SubgroupExistsUnique

end TheoryLayer.Groups
