import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Bounds and cofinality of an ordinal

Definitions 4.2 and the paragraph following Example 4.3 of
`literature/nonfree_tree_algebra_lecture.pdf` (printed pages 22--23).

The paper regards a subset of an ordinal `δ` as a set of elements of `δ.ToType`.
This makes the condition `b < δ` implicit in a bound `b : δ.ToType`.  The
cofinality and regular-cardinal notions are the corresponding Mathlib notions:
`Ordinal.cof` and `Cardinal.IsRegular`.
 -/

namespace Paper

universe u

noncomputable section

/-- A subset `U` of `δ` is bounded in `δ` when it has an upper bound in `δ`.

This is exactly the paper's condition that some `b < δ` satisfies `u ≤ b` for
every `u ∈ U`; `BddAbove` is used so that the standard Mathlib API applies.
 -/
def IsBoundedIn (δ : Ordinal.{u}) (U : Set δ.ToType) : Prop :=
  BddAbove U

/-- A subset `U` of `δ` is unbounded in `δ` when every `b < δ` is strictly
exceeded by an element of `U`.

The strict inequality is intentional.  In particular, when `δ` is a successor
ordinal, its top element prevents any subset from being unbounded in this
sense, even though that subset may be cofinal.
 -/
def IsUnboundedIn (δ : Ordinal.{u}) (U : Set δ.ToType) : Prop :=
  ∀ b : δ.ToType, ∃ u ∈ U, b < u

/-- A subset `U` of `δ` is cofinal in `δ` when every `a < δ` is below or equal
to an element of `U`.

This is Mathlib's `IsCofinal` predicate on `δ.ToType`, so it intentionally uses
`≤` and agrees with the paper on successor ordinals as well as limits.
 -/
abbrev IsCofinalIn (δ : Ordinal.{u}) (U : Set δ.ToType) : Prop :=
  IsCofinal U

/-- The cofinality `cf(δ)` from Definition 4.2.

Mathlib's `Ordinal.cof` is the least cardinality of a cofinal subset of the
ordinal, including `cof 0 = 0` and `cof (δ + 1) = 1`.
 -/
abbrev cofinality (δ : Ordinal.{u}) : Cardinal.{u} :=
  Ordinal.cof δ

/-- Regularity of an infinite cardinal from Definition 4.2.

Mathlib's `Cardinal.IsRegular κ` is definitionally the same notion: `κ` is
infinite and its initial ordinal has cofinality `κ` (equivalently, every
subset of cardinality less than `κ` is bounded below `κ`).
 -/
abbrev IsRegularCardinal (κ : Cardinal.{u}) : Prop :=
  Cardinal.IsRegular κ

end
end Paper
