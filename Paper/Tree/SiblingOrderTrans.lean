import Paper.Tree.SiblingFromTerminal

/-!
# Sibling order is transitive

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- Sibling order is transitive. Source: Definition 3.5, p. 12.

Proof: display the first node as a terminal. Both sibling comparisons force all
three nodes to have its triple list; transitivity of final scalar order finishes. -/
theorem Node.siblingLess_trans {L : Set (Ordinal.{u})} {I : Tree L}
    {x y z : I.Node} (hxy : x.SiblingLess y) (hyz : y.SiblingLess z) :
    x.SiblingLess z := by
  have hcopy := hxy
  obtain ⟨n, hn, _⟩ := hcopy
  obtain ⟨ts, a, _, ha⟩ := x.terminal_of_length n hn
  obtain ⟨b, hb, hab⟩ := x.siblingLess_from_terminal ha hxy
  obtain ⟨c, hc, hbc⟩ := y.siblingLess_from_terminal hb hyz
  exact (Node.siblingLess_terminal_iff ha hc).mpr ⟨rfl, hab.trans hbc⟩

end Paper.Tree
