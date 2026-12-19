import Paper.Tree.StationarySum
import Paper.Tree.SupportRestriction

/-!
# The root and restrictions stay in support cuts

Source: Definition 4.11, p. 27, and Lemma 4.14, p. 29, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The root belongs to every support cut, even the cut at zero.
Source: the empty-support convention in Definition 4.11, p. 27.

Proof: membership in the root's support requires that it differ from the root,
so its support is empty and every support bound holds. -/
theorem omittedTreeCut_root_mem (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u}) :
    (omittedStationaryTree γ).root ∈ omittedTreeCut γ β := by
  intro a ha
  exact (ha.1 rfl).elim

/-- Every total restriction of a cut node remains in the same cut.
Source: the closure paragraph of Definition 4.11, p. 27.

Proof: support of a restriction is contained in support of its input, which is
already contained in the initial ordinal interval defining the cut. -/
theorem omittedTreeCut_restrict_mem (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u})
    (w : (omittedStationaryTree γ).Node) (hw : w ∈ omittedTreeCut γ β)
    (i : ℕ) (m : Fin 3) : w.restrict i m ∈ omittedTreeCut γ β := by
  intro a ha
  exact hw (TaggedSum.support_restrict_subset (Cardinals.lam.{u}).ord
    (Cardinal.ord_pos.mpr (Cardinal.succ_pos _)) (omittedTags γ) (omittedTags_subset γ)
    (stationarySummands (omittedTags γ) (omittedTags_subset γ)) w.val w.property i m ha)

end Paper
