/-!
# Book: logic

This file imports nothing. It contains the three general devices which the other books use.

* **There is exactly one.** `∃! x, P x` says that some `x` has the property `P`, and every `y` which has it is equal
  to `x`.
* **The.** From a proof `h` of "there is exactly one `x` with `P x`" one obtains that `x`, written `the h`. It cannot
  be formed without the proof, and it does not depend on which proof is given.
* **Classical logic.** Every statement is true or false, so `if P then a else b` is defined for every statement `P`:
  it is `a` if `P` is true and `b` if `P` is false.

The book has no claims. The two properties of `the` (it has the property `P`, and it is the only object with it)
are proved in the proof file `TheoryLayer/Proofs/Logic.lean`.

**How the other books state and use claims.** What a book claims and does not prove is collected in a class named
`Claims`, and a book may collect its claims in steps, `Claims1`, then `Claims`. One writes `variable [Claims1]` for
"assume the first claims"; what follows may then use the objects these claims describe. A later step, or a later
book, extends the earlier one, and so includes it: whoever assumes the later claims has the earlier ones too.
-/

namespace TheoryLayer.Logic

/-! ## There is exactly one -/

/-- There is exactly one `x` with the property `P`: some `x` has it, and every `y` which has it is equal to `x`. -/
noncomputable def ExistsUnique.{u} {α : Sort u} (P : α → Prop) : Prop := ∃ x, P x ∧ ∀ y, P y → y = x

/-- `∃! x, P x` and `∃! x : α, P x` are notation for `ExistsUnique fun x => P x`. -/
scoped syntax "∃! " ident (" : " term)? ", " term : term
scoped macro_rules
  | `(∃! $x:ident, $p) => `(ExistsUnique fun $x => $p)
  | `(∃! $x:ident : $t, $p) => `(ExistsUnique fun ($x : $t) => $p)

/-! ## The object described by a statement -/

/-- **The** `x` with `P x`: the object described by a true statement "there is exactly one `x` with `P x`".
It can only be formed from a proof `h` of that statement, and it does not depend on which proof is given. -/
noncomputable def the.{u} {α : Sort u} {P : α → Prop} (h : ExistsUnique P) : α := Classical.choose h

/-! ## Classical logic

Every statement is true or false. Hence `if P then a else b` makes sense for every statement `P`: its value is `a` if
`P` is true and `b` if `P` is false. In Lean this is the classical decision of statements, `Classical.propDecidable`;
the line below makes it available in every book which opens `TheoryLayer.Logic`. -/

attribute [scoped instance low] Classical.propDecidable

end TheoryLayer.Logic
