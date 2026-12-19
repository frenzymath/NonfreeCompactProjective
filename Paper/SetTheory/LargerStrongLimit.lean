import Mathlib.SetTheory.Cardinal.Aleph
import Paper.SetTheory.StrongLimit

/-!
# Arbitrarily large uncountable strong-limit bounds

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.1,
p. 65, and the common-bound construction in §10.5, p. 73.
-/

universe u

namespace Paper

/-- Every cardinal is strictly below an uncountable strong-limit cardinal.

Source: Definition 10.1 and §10.5 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 65 and 73.

Proof: Put `c = max κ ℵ₀` and take the beth number at `c.ord + ω`.
Its index is a nonzero limit ordinal, so this beth number is strong-limit.
Strict monotonicity of beth and `c ≤ beth c.ord` put it strictly above `c`,
and hence strictly above both `κ` and `ℵ₀`. This is the paper's countable
power-set iteration, starting from a possibly larger cardinal.
-/
theorem exists_uncountableStrongLimit_gt (κ : Cardinal.{u}) :
    ∃ μ : Cardinal.{u}, IsUncountableStrongLimit μ ∧ κ < μ := by
  let c := max κ Cardinal.aleph0
  have hlt : c < Cardinal.beth (c.ord + Ordinal.omega0) :=
    (Cardinal.le_beth_ord c).trans_lt
      (Cardinal.beth_strictMono (lt_add_of_pos_right _ Ordinal.omega0_pos))
  refine ⟨Cardinal.beth (c.ord + Ordinal.omega0), ⟨?_, ?_⟩, ?_⟩
  · exact (le_max_right _ _).trans_lt hlt
  · exact Cardinal.isStrongLimit_beth.mpr
      (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0).isSuccPrelimit
  · exact (le_max_left _ _).trans_lt hlt

end Paper
