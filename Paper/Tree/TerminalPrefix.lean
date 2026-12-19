import Paper.Tree.Basic

/-!
# The prefix before a terminal node's final scalar is exactly its triple list

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The prefix before a terminal node's final scalar is exactly its triple list.
Source: Definition 3.3, p. 11.

Proof: the raw sequence is the triple list mapped into tagged entries followed by
one scalar. Taking the length of the triple list removes precisely that scalar. -/
theorem RawNode.rawPrefix_terminal_length {L : Set (Ordinal.{u})}
    (ts : List (Triple L)) (a : Scalar L) :
    (RawNode.terminal ts a).rawPrefix ts.length = ts.map (fun t ↦ some (Sum.inl t)) := by
  simpa only [RawNode.rawPrefix, List.length_map] using
    (List.take_left (l₁ := ts.map (fun t ↦ some (Sum.inl t)))
      (l₂ := [some (Sum.inr a)]))

end Paper
