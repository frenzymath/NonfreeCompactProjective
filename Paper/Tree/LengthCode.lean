import Paper.Tree.NodeData
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Natural-number codes for raw-node lengths

Source: the counting-record paragraph of Lemma 4.14, page 30 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.RawNode
universe u

/-- A natural-number marker for length: zero for branches, one for the root,
and n+2 for a terminal with n triples. Source: Lemma 4.14, page 30. -/
def lengthCode {L : Set (Ordinal.{u})} : RawNode L → ℕ
  | .root => 1
  | .terminal ts _ => ts.length + 2
  | .branch _ => 0

/-- Equal natural length markers give equal ordinal lengths.
Source: the countable length metadata in Lemma 4.14, page 30.

Proof: Distinct constructors have disjoint markers. Two terminal markers recover the
same number of triples by cancellation of two, so their ordinal lengths agree. Two
roots have length zero and two branches have length omega. -/
theorem length_eq_of_lengthCode_eq {L : Set (Ordinal.{u})} {v w : RawNode L}
    (h : v.lengthCode = w.lengthCode) : v.length = w.length := by
  cases v with
  | root => cases w <;> simp_all [lengthCode, length]
  | terminal ts a =>
      cases w with
      | root => simp_all [lengthCode]
      | terminal us b =>
          have hn : ts.length = us.length := by
            simpa only [lengthCode, Nat.add_right_cancel_iff] using h
          simp only [length, hn]
      | branch f => simp_all [lengthCode]
  | branch f => cases w <;> simp_all [lengthCode, length]

end Paper.RawNode
