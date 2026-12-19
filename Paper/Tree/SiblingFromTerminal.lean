import Paper.Tree.TerminalSiblingOrder
import Paper.Tree.TerminalOfLength

/-!
# A sibling of a displayed terminal node has exactly its triple list

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- A sibling of a displayed terminal node has exactly its triple list.
Source: Definition 3.5, p. 12.

Proof: sibling order supplies a common positive finite length. The terminal-form
characterization gives the other node's triple list and final scalar, and the
terminal sibling-order equivalence identifies the list and orders the scalars. -/
theorem Node.siblingLess_from_terminal {L : Set (Ordinal.{u})} {I : Tree L}
    {r y : I.Node} {ts : List (Triple L)} {a : Scalar L}
    (hr : r.val = .terminal ts a) (hy : r.SiblingLess y) :
    ∃ b : Scalar L, y.val = .terminal ts b ∧ a < b := by
  have hcopy := hy
  obtain ⟨n, hn, hn', _⟩ := hcopy
  obtain ⟨us, b, _, hb⟩ := y.terminal_of_length n hn'
  obtain ⟨he, hab⟩ := (Node.siblingLess_terminal_iff hr hb).mp hy
  subst us
  exact ⟨b, hb, hab⟩

end Paper.Tree
