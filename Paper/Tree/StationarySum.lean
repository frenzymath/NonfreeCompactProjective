import Paper.Tree.Stationary
import Paper.Tree.TaggedSumSupportShift

/-!
# The stationary tagged sums, omitted summands, support, and cuts

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pp. 26–27.
Use the literal ordinal-block realization with one common root. The stationary trees are
indexed by the canonical small copy of ordinals below lambda; their tags are the corresponding
actual ordinals. Support uses the tag and unshifted labels, and membership in a cut requires
strictly smaller labels than its ordinal bound. The generic support data and their
representation theorem are imported, so no second notion of support or shift is introduced.
-/

noncomputable section

universe u

namespace Paper

/-- The summand family in Definition 4.11, pp. 26–27: use exactly `I_xi` for
each ordinal tag `xi` in `H`. The canonical order isomorphism converts the
bounded ordinal tag to the small index type already used by Definition 4.10. -/
def stationarySummands (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) :
    H → Tree (Set.Iio (Cardinals.lam.{u}).ord) :=
  fun xi ↦ stationaryTree (Ordinal.ToType.mk ⟨xi.val, hH xi.property⟩)

/-- The tagged sum of `(I_xi)_{xi in H}` with one common root, as in
Definition 4.11, pp. 26–27 of `literature/nonfree_tree_algebra_lecture.pdf`.
Only position zero is shifted, by the ordinal map `a ↦ lambda * xi + a`.
In particular all entries of a first triple shift, whereas a terminal scalar
shifts only when there are no preceding triples. Positivity of `lambda` follows
from its definition as a successor cardinal and `Cardinal.ord_pos`. -/
def stationaryTaggedSum (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) :
    Tree (TaggedSum.labels (Cardinals.lam.{u}).ord H) :=
  TaggedSum.tree (Cardinals.lam.{u}).ord
    (Cardinal.ord_pos.mpr (Cardinal.succ_pos _)) H hH (stationarySummands H hH)

/-- Support of a node of the stationary tagged sum: its tag and original
unshifted scalar labels, with empty support for the root (Definition 4.11,
p. 27 of `literature/nonfree_tree_algebra_lecture.pdf`). -/
def stationarySumSupport (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) (w : (stationaryTaggedSum H hH).Node) :
    Set (Ordinal.{u}) :=
  TaggedSum.support (Cardinals.lam.{u}).ord H (stationarySummands H hH) w.val

/-- The tags below `lambda` except `gamma`, for the sum `J_gamma` of
Definition 4.11, p. 27 of `literature/nonfree_tree_algebra_lecture.pdf`.
The omitted index is interpreted by its canonical underlying ordinal. -/
def omittedTags (γ : (Cardinals.lam.{u}).ord.ToType) : Set (Ordinal.{u}) :=
  {xi | xi < (Cardinals.lam.{u}).ord ∧ xi ≠ (γ : Ordinal.{u})}

/-- Every retained tag lies below `lambda` (Definition 4.11, p. 27).

Proof: this is the first conjunct in the defining predicate of `omittedTags`. -/
theorem omittedTags_subset (γ : (Cardinals.lam.{u}).ord.ToType) :
    omittedTags γ ⊆ Set.Iio (Cardinals.lam.{u}).ord :=
  fun _ h ↦ h.1

/-- The tree `J_gamma`, the literal tagged sum omitting only `I_gamma`
(Definition 4.11, p. 27 of `literature/nonfree_tree_algebra_lecture.pdf`). -/
def omittedStationaryTree (γ : (Cardinals.lam.{u}).ord.ToType) :
    Tree (TaggedSum.labels (Cardinals.lam.{u}).ord (omittedTags γ)) :=
  stationaryTaggedSum (omittedTags γ) (omittedTags_subset γ)

/-- The support of a node in `J_gamma`, specializing the same support function
of the full tagged-sum construction (Definition 4.11, p. 27). -/
abbrev omittedTreeSupport (γ : (Cardinals.lam.{u}).ord.ToType)
    (w : (omittedStationaryTree γ).Node) : Set (Ordinal.{u}) :=
  stationarySumSupport (omittedTags γ) (omittedTags_subset γ) w

/-- The cut `J_gamma[beta]` of Definition 4.11, p. 27 of
`literature/nonfree_tree_algebra_lecture.pdf`, for the paper's bounds
`beta ≤ lambda`. The same support predicate is defined for all
ordinal bounds. Every support entry, including the tag, must be strictly below
`beta`; equality to the bound excludes the node. -/
def omittedTreeCut (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u}) :
    Set ((omittedStationaryTree γ).Node) :=
  {w | omittedTreeSupport γ w ⊆ Set.Iio β}

/-- Membership in a cut is exactly the strict support bound from
Definition 4.11, p. 27.

Proof: unfold set membership, the cut predicate, and ordinal interval membership. -/
theorem mem_omittedTreeCut_iff (γ : (Cardinals.lam.{u}).ord.ToType)
    (β : Ordinal.{u}) (w : (omittedStationaryTree γ).Node) :
    w ∈ omittedTreeCut γ β ↔ ∀ a ∈ omittedTreeSupport γ w, a < β :=
  Iff.rfl

end Paper
