import Paper.Tree.TriplePrefix

/-!
# At an actual triple, restriction keeps its preceding triple list and selects

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- At an actual triple, restriction keeps its preceding triple list and selects
its indicated scalar. Source: Definition 3.3, p. 11.

Proof: root and scalar cases cannot satisfy the entry hypothesis. The actual
triple cases of the terminal and branch restriction definitions give the result. -/
theorem RawNode.restrict_of_entry_triple {L : Set (Ordinal.{u})} (w : RawNode L)
    (i : ℕ) (t : Triple L) (h : w.entry i = some (Sum.inl t)) (m : Fin 3) :
    w.restrict i m = .terminal (w.triplePrefix i) (t m) := by
  cases w with
  | root => simp [entry] at h
  | terminal ts a =>
      by_cases hi : i < ts.length
      · have ht : ts.get ⟨i, hi⟩ = t := by simpa [entry, hi] using h
        simp only [restrict, dite_eq_left hi, triplePrefix, ht]
      · simp [entry, hi] at h
  | branch f =>
      have ht : f i = t := by simpa [entry] using h
      simp [restrict, triplePrefix, ht]

end Paper
