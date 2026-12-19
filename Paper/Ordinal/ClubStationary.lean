import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Paper.Ordinal.BoundsCofinality

/-!
# Club and stationary subsets of an initial ordinal

Definition 4.6 of `literature/nonfree_tree_algebra_lecture.pdf` (printed page 24).

For a cardinal `κ`, the type `κ.ord.ToType` is the ordinal initial segment
strictly below its initial ordinal.  Consequently all sets below are already
sets of ordinals below `κ`; no extra membership predicate is needed.
 -/

namespace Paper

universe u

/-! ### Closed and club sets -/

/-- A subset of the ordinals below `κ` is closed under nonempty suprema that
remain below `κ`.

`DirSupClosed` is exactly the order-theoretic formulation: for every nonempty
subset of `C` with a least upper bound in `κ.ord.ToType`, that least upper bound
is again in `C`.  The ambient type guarantees that the supremum remains below
`κ`.

Source: Definition 4.6, `literature/nonfree_tree_algebra_lecture.pdf`, p. 24.
 -/
def IsClosedIn (κ : Cardinal.{u}) (C : Set κ.ord.ToType) : Prop :=
  DirSupClosed C

/-- A subset of the ordinals below `κ` is club when it is closed and every
ordinal below `κ` is strictly exceeded by a member of the set.

The strict inequality follows the paper's definition of unboundedness.  On the
uncountable regular initial ordinals used in the paper this is equivalent to
Mathlib's `IsClub`, whose cofinality field uses `≤`.

Source: Definition 4.6, `literature/nonfree_tree_algebra_lecture.pdf`, p. 24.
 -/
def IsClubIn (κ : Cardinal.{u}) (C : Set κ.ord.ToType) : Prop :=
  IsClosedIn κ C ∧ IsUnboundedIn κ.ord C

/-! ### Stationary sets -/

/-- A subset `S` of the ordinals below `κ` is stationary when it meets every
club subset of that ordinal.

Source: Definition 4.6, `literature/nonfree_tree_algebra_lecture.pdf`, p. 24.
 -/
def IsStationaryIn (κ : Cardinal.{u}) (S : Set κ.ord.ToType) : Prop :=
  ∀ C : Set κ.ord.ToType, IsClubIn κ C → (S ∩ C).Nonempty

/-- A subset `S` of the ordinals below `κ` is nonstationary when some club is
disjoint from it.

Source: Definition 4.6, `literature/nonfree_tree_algebra_lecture.pdf`, p. 24.
 -/
def IsNonstationaryIn (κ : Cardinal.{u}) (S : Set κ.ord.ToType) : Prop :=
  ∃ C : Set κ.ord.ToType, IsClubIn κ C ∧ Disjoint S C

/-! ### Countable-cofinality stratum -/

/-- The ordinals below `λ` with countable cofinality, denoted
`S_ω^λ` in the paper.

Source: Definition 4.6, `literature/nonfree_tree_algebra_lecture.pdf`, p. 24.
 -/
def S_omega (lam : Cardinal.{u}) : Set lam.ord.ToType :=
  {δ | Paper.cofinality (δ : Ordinal.{u}) = Cardinal.aleph0}

end Paper
