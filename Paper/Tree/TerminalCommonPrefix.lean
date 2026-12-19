import Paper.Tree.TerminalPrefix
import Paper.Tree.TerminalOfLength

/-!
# Nodes at one positive finite level with equal prefixes have a common terminal

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Nodes at one positive finite level with equal prefixes have a common terminal
triple list. Source: the sibling-fibre definition in Lemma 4.14, p. 29.

Proof: their length displays each as a terminal with the same number of triples.
Their equal prefixes are equal mapped triple lists, and tagging is injective. -/
theorem Tree.Node.common_terminal_of_prefix {L : Set (Ordinal.{u})} {I : Tree L}
    {r r' : I.Node} (n : ℕ) (hr : r.length = (n + 1 : ℕ))
    (hr' : r'.length = (n + 1 : ℕ)) (hp : r.rawPrefix n = r'.rawPrefix n) :
    ∃ ts : List (Triple L), ∃ a a' : Scalar L,
      r.val = .terminal ts a ∧ r'.val = .terminal ts a' := by
  obtain ⟨ts, a, ht, ha⟩ := r.terminal_of_length n hr
  obtain ⟨us, b, hu, hb⟩ := r'.terminal_of_length n hr'
  have hpv : r.rawPrefix n = ts.map (fun t ↦ (some (Sum.inl t) : RawEntry L)) := by
    rw [← ht, Tree.Node.rawPrefix, ha, RawNode.rawPrefix_terminal_length]
  have hpw : r'.rawPrefix n = us.map (fun t ↦ (some (Sum.inl t) : RawEntry L)) := by
    rw [← hu, Tree.Node.rawPrefix, hb, RawNode.rawPrefix_terminal_length]
  have he : ts = us := (List.map_injective_iff.mpr (by
    intro x y hh
    exact Sum.inl.inj (Option.some.inj hh))) (hpv.symm.trans (hp.trans hpw))
  subst us
  exact ⟨ts, a, b, ha, hb⟩

end Paper
