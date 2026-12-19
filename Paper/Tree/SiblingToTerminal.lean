import Paper.Tree.TerminalSiblingOrder
import Paper.Tree.TerminalOfLength

/-!
# A node below a terminal in sibling order has the same triple list

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- A node below a terminal in sibling order has the same triple list.
Source: Definition 3.5, p. 12.

Proof: use the common finite length to display the first node as a terminal,
then the terminal sibling-order equivalence identifies its triple list. -/
theorem Node.siblingLess_to_terminal {L : Set (Ordinal.{u})} {I : Tree L}
    {r y : I.Node} {ts : List (Triple L)} {a : Scalar L}
    (hr : r.val = .terminal ts a) (hy : y.SiblingLess r) :
    ∃ b : Scalar L, y.val = .terminal ts b ∧ b < a := by
  have hcopy := hy
  obtain ⟨n, hn, hn', _⟩ := hcopy
  obtain ⟨us, b, _, hb⟩ := y.terminal_of_length n hn
  obtain ⟨he, hab⟩ := (Node.siblingLess_terminal_iff hb hr).mp hy
  subst us
  exact ⟨b, hb, hab⟩

end Paper.Tree
