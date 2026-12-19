import Paper.Tree.TaggedSumSupportShift

/-!
# Support labels are visible in finite restrictions

Source: the first-exit paragraph of Lemma 4.14, page 29 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.TaggedSum
universe u

/-- Every support label of a tagged carrier member occurs in one of its restrictions.
Source: Lemma 4.14, page 29, first-exit paragraph.

Proof: The root has no support labels. Represent a nonroot carrier member by its tag
and unshifted source node. A terminal is fixed by restriction at its final scalar, so
its entire support occurs in that restriction. For a branch, its tag occurs in the
restriction at level zero, while a scalar at level i and choice m occurs in that
restriction. Restrictions commute with shifting, and the support-shift theorem reads
the tag and source labels from each displayed restricted node. These cases exhaust
every label and every node constructor. -/
theorem support_covered_by_restrictions (lam : Ordinal.{u}) (hlam : 0 < lam)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam)
    (K : H → Tree (Set.Iio lam)) (w : RawNode (labels lam H))
    (hw : w ∈ carrier lam H K) :
    ∀ a ∈ support lam H K w, ∃ i m, a ∈ support lam H K (w.restrict i m) := by
  rcases hw with rfl | ⟨xi, v, hv, hnv, rfl⟩
  · intro a ha
    exact (ha.1 rfl).elim
  · intro a ha
    rw [support_shift lam hlam H hH K xi v hv hnv] at ha
    have hcomm := (construction_validity lam hlam H hH K).2.2.1 xi v hv
    cases v with
    | root => exact (hnv rfl).elim
    | terminal ts b =>
        refine ⟨ts.length, 0, ?_⟩
        rw [hcomm, RawNode.restrict, dite_eq_right (Nat.lt_irrefl _)]
        rw [support_shift lam hlam H hH K xi (.terminal ts b) hv hnv]
        exact ha
    | branch f =>
        rcases ha with htag | ⟨i, m, rfl⟩
        · refine ⟨0, 0, ?_⟩
          rw [hcomm, support_shift lam hlam H hH K xi _ ((K xi).restrict_mem hv 0 0)
            (by simp [RawNode.restrict])]
          exact Or.inl htag
        · refine ⟨i, m, ?_⟩
          rw [hcomm, support_shift lam hlam H hH K xi _ ((K xi).restrict_mem hv i m)
            (by simp [RawNode.restrict])]
          exact Or.inr (Or.inl rfl)

end Paper.TaggedSum
