import Paper.Tree.StationarySum
import Paper.Tree.SupportCoveredByRestrictions

/-!
# A least exit level from a support cut

Source: Lemma 4.14, page 29 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper
universe u

/-- Every node outside a support cut has a first natural restriction level outside it.
Source: Lemma 4.14, page 29, first-exit paragraph.

Proof: If every restriction were in the cut, every support label of the node would be
below beta, because every such label occurs in a restriction. This contradicts being
outside the cut. Choose the least level at which some choice is outside. Its minimality
makes every choice at each earlier level belong to the cut. The argument includes
branches, terminals fixed by their final-scalar restriction, and arbitrary cut bounds;
the root cannot satisfy the outside hypothesis. -/
theorem omittedTree_exists_first_exit (γ : (Cardinals.lam.{u}).ord.ToType)
    (β : Ordinal.{u}) (w : (omittedStationaryTree γ).Node)
    (hw : w ∉ omittedTreeCut γ β) :
    ∃ k : ℕ, (∃ m : Fin 3, w.restrict k m ∉ omittedTreeCut γ β) ∧
      ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ omittedTreeCut γ β := by
  classical
  have hex : ∃ i : ℕ, ∃ m : Fin 3, w.restrict i m ∉ omittedTreeCut γ β := by
    by_contra h
    apply hw
    intro a ha
    obtain ⟨i, m, hi⟩ := TaggedSum.support_covered_by_restrictions
      (Cardinals.lam.{u}).ord (Cardinal.ord_pos.mpr (Cardinal.succ_pos _))
      (omittedTags γ) (omittedTags_subset γ)
      (stationarySummands (omittedTags γ) (omittedTags_subset γ)) w.val w.property a ha
    have hm : w.restrict i m ∈ omittedTreeCut γ β := by
      by_contra hm
      exact h ⟨i, m, hm⟩
    exact hm hi
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro i hi m
  by_contra hm
  exact Nat.find_min hex hi ⟨m, hm⟩

end Paper
