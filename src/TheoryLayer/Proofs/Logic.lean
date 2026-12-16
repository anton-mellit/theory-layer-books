import TheoryLayer.Books.Logic

/-!
# Proofs for the book `TheoryLayer.Books.Logic`

Untrusted proof code. The two properties of `the`.
-/

namespace TheoryLayer.Proofs.Logic

open TheoryLayer.Logic (ExistsUnique the)

/-- `the h` has the property `P`. -/
theorem the_spec.{u} {α : Sort u} {P : α → Prop} (h : ExistsUnique P) : P (the h) :=
  (Classical.choose_spec h).1

/-- Every `y` with `P y` is `the h`. -/
theorem eq_the.{u} {α : Sort u} {P : α → Prop} (h : ExistsUnique P) (y : α) (hy : P y) : y = the h :=
  (Classical.choose_spec h).2 y hy

end TheoryLayer.Proofs.Logic
