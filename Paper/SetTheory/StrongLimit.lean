import Mathlib.SetTheory.Cardinal.Order

/-!
# Uncountable strong-limit cardinals for the bounded test site

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.1, p. 65.

The paper fixes one cardinal `κ` that is uncountable and closed under cardinal
power sets below `κ`.  Mathlib's `Cardinal.IsStrongLimit` supplies the latter
closure and also requires nonzeroness, but deliberately permits `ℵ₀`; the paper's
strict inequality `ℵ₀ < κ` is therefore recorded separately here.
-/

universe u

namespace Paper

/-- The fixed bound in Definition 10.1, p. 65: `κ` is uncountable and strong-limit.

The first conjunct excludes `κ = ℵ₀`.  The second conjunct is Mathlib's exact
strong-limit predicate, namely nonzeroness together with `2 ^ μ < κ` for every
`μ < κ`.  No regularity or inaccessibility hypothesis is part of this notion;
the same cardinal satisfying this predicate is passed to the bounded test-space,
covering-family, presheaf, and sheaf constructions.
-/
def IsUncountableStrongLimit (κ : Cardinal.{u}) : Prop :=
  Cardinal.aleph0 < κ ∧ Cardinal.IsStrongLimit κ

end Paper
