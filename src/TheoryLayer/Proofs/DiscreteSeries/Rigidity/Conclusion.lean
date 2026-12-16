import TheoryLayer.Proofs.DiscreteSeries.Rigidity.Solutions

/-!
# The kernel is unique and reproduces the solutions

Untrusted proof code. Proofs of the conjectures `KernelExistsUnique` and `ReproducingFormula` of the book
`TheoryLayer.Drafts.DiscreteSeries`, for the gap `2000 n³`. `Kernel.lean` proves both from the hypothesis `Core`
(`kernelExistsUnique_of_core`, `reproducingFormula_of_core`), and `Core` holds (`core`, `Rigidity/Solutions.lean`):
the `ℓ`-coefficient of every solution is a `K`-highest Casimir eigenfunction in `L²`, which the rigidity theorem of
the compact edition places in the discrete series.
-/

namespace TheoryLayer.Proofs.DiscreteSeries.Rigidity

/-- **The conjecture `KernelExistsUnique`**: for the gap `2000 n³`, there is exactly one kernel. -/
theorem kernelExistsUnique [TheoryLayer.DiscreteSeries.Claims1] : TheoryLayer.Proofs.DiscreteSeries.Old.KernelExistsUnique :=
  Kernel.kernelExistsUnique_of_core core

/-- **The conjecture `ReproducingFormula`**: for the gap `2000 n³`, every solution is reproduced by the kernel. -/
theorem reproducingFormula [TheoryLayer.DiscreteSeries.Claims1] : TheoryLayer.Proofs.DiscreteSeries.Old.ReproducingFormula :=
  Kernel.reproducingFormula_of_core core

end TheoryLayer.Proofs.DiscreteSeries.Rigidity
