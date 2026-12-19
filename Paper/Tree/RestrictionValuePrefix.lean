import Paper.Tree.PrefixEntryExt
import Paper.Tree.RestrictEarlierEntry
import Paper.Tree.RestrictionTestData
import Paper.Tree.RestrictionShape

/-!
# A normalized value that still extends past a prefix cutoff retains its

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- A normalized value that still extends past a prefix cutoff retains its
starting node's prefix. Source: the prefix checks of Lemma 4.14, p. 30.

Proof: an unchanged value is immediate. A restriction at j has length at most
j+1, so extending past i forces i≤j. Every position below i is strictly before
j and restriction leaves its entry unchanged. Entrywise prefix extensionality
then gives the claim. -/
theorem Node.restrictionValue_rawPrefix {L : Set (Ordinal.{u})} {I : Tree L}
    (w : I.Node) (s : RestrictionIndex) (i : ℕ)
    (hi : (i : Ordinal.{u}) < (w.restrictionValue s).length) :
    (w.restrictionValue s).rawPrefix i = w.rawPrefix i := by
  cases s with
  | none => rfl
  | some p =>
      rcases p with ⟨j, m⟩
      have hij : i ≤ j := by
        have hi' : (i : Ordinal.{u}) < ((j + 1 : ℕ) : Ordinal.{u}) :=
          hi.trans_le (by rw [Node.restrictionValue, Node.restrict_length]; exact min_le_right _ _)
        have : i < j + 1 := by exact_mod_cast hi'
        omega
      apply (RawNode.rawPrefix_eq_iff _ _ i).mpr
      intro n hn
      exact RawNode.restrict_entry_of_lt w.val n j (hn.trans_le hij) m

end Paper.Tree
