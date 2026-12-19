import Paper.Tree.TaggedSumSupport

/-!
# Restrictions retain only existing scalar labels

Source: the support-cut closure paragraph after Definition 4.11, page 27, and the term
closure observation in the proof of Lemma 4.14, page 29, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A total restriction adds no scalar label to the support of an unshifted raw node.
Source: Definition 4.11, page 27, and Lemma 4.14, page 29.

Proof: The root is fixed. A restriction past the triple positions of a terminal fixes
that terminal. At a triple position, its new scalar is an entry of the selected existing
triple, and every retained prefix triple is in the old list. A branch restriction has
one selected branch scalar and a finite prefix of its indexed triples. All their labels
were already present in the branch support. These are all constructors and positions.
-/
theorem RawNode.scalarSupport_restrict_subset {L : Set (Ordinal.{u})} (v : RawNode L)
    (i : ℕ) (m : Fin 3) : (v.restrict i m).scalarSupport ⊆ v.scalarSupport := by
  cases v with
  | root => exact Set.Subset.rfl
  | terminal ts s =>
      by_cases hi : i < ts.length
      · simp only [RawNode.restrict, dite_eq_left hi]
        rintro a (ha | ⟨t, ht, j, rfl⟩)
        · rw [Set.mem_singleton_iff] at ha
          subst a
          exact Or.inr ⟨ts.get ⟨i, hi⟩, List.get_mem _ _, m, rfl⟩
        · exact Or.inr ⟨t, List.mem_of_mem_take ht, j, rfl⟩
      · simp only [RawNode.restrict, dite_eq_right hi]
        exact Set.Subset.rfl
  | branch f =>
      rintro a (ha | ⟨t, ht, j, rfl⟩)
      · rw [Set.mem_singleton_iff] at ha
        subst a
        exact ⟨i, m, rfl⟩
      · obtain ⟨n, rfl⟩ := List.mem_ofFn.mp ht
        exact ⟨n.val, j, rfl⟩

end Paper
