import Paper.Tree.TriplePrefix

/-!
# Before an actual triple the raw prefix is exactly the tagged triple prefix

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Before an actual triple the raw prefix is exactly the tagged triple prefix.
Source: Definition 3.3, p. 11.

Proof: in the terminal case the cutoff is within the triple list, so the final
scalar is excluded and take commutes with map. In the branch case map commutes
with the finite indexing function defining the prefix. -/
theorem RawNode.rawPrefix_of_entry_triple {L : Set (Ordinal.{u})} (w : RawNode L)
    (i : ℕ) (t : Triple L) (h : w.entry i = some (Sum.inl t)) :
    w.rawPrefix i = (w.triplePrefix i).map (fun t ↦ (some (Sum.inl t) : RawEntry L)) := by
  cases w with
  | root => simp [entry] at h
  | terminal ts a =>
      by_cases hi : i < ts.length
      · simp only [rawPrefix, triplePrefix]
        rw [List.take_append_of_le_length (by simpa using hi.le), List.map_take]
      · simp [entry, hi] at h
  | branch f => simp [rawPrefix, triplePrefix, List.map_ofFn, Function.comp_def]

end Paper
