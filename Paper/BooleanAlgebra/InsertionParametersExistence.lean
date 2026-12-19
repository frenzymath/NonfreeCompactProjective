import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.CountableDenseJoins

/-!
# Choosing insertion parameters at a prescribed point

Source: Definition 7.1, pp. 42--43 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

namespace Paper

/-- Any element of a complete ccc algebra can be used as the insertion point with precisely
the prescribed old dense algebra and factor generators.

Source: Definition 7.1, pp. 42--43 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Express the point as a countable disjoint join from the dense algebra, using the
maximal-antichain argument of Lemma 8.6. Retain exactly the indices with positive terms.
They are a subset of the natural numbers, their pieces are positive and disjoint, and each
lies below the prescribed point. If a positive old element below that point met none of
the retained pieces, it would be disjoint from every term, including the zero terms. It
would therefore be disjoint from their join, although it lies below that join, a
contradiction. These are exactly the fields of the insertion-parameter record.
-/
theorem exists_insertionParameters {C G : Type u}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] [Nontrivial G]
    (A : BooleanSubalgebra C) (hA : IsOrderDense (A : Set C))
    (hC : BooleanAlgebra.IsCCC C) (hG : IsKnaster G)
    (X : Set G) (hX : BooleanSubalgebra.closure X = ⊤) (u : C) :
    ∃ p : BooleanInsertionParameters C G,
      p.oldDense = A ∧ p.generators = X ∧ p.element = u := by
  classical
  obtain ⟨a, ha_le, ha_disj, ha_join⟩ :=
    (BooleanAlgebra.exists_countable_disjoint_dense_join hC A hA u).2
  let labels : Set ℕ := {n | ⊥ < (a n : C)}
  let pieces (n : labels) : C := a n.val
  have hmax : ∀ d ∈ A, ⊥ < d → d ≤ u → ∃ n : labels, ¬Disjoint (pieces n) d := by
    intro d _ hd hdu
    by_contra! hnone
    have hdisj : ∀ n, Disjoint (a n : C) d := by
      intro n
      by_cases hn : ⊥ < (a n : C)
      · exact hnone ⟨n, hn⟩
      · have hz : (a n : C) = ⊥ := by
          simpa only [bot_lt_iff_ne_bot, not_not] using hn
        rw [hz]
        exact disjoint_bot_left
    have hdisjU : Disjoint u d := ha_join ▸ iSup_disjoint_iff.mpr hdisj
    exact (ne_of_gt hd) (hdisjU.symm.eq_bot_of_le hdu)
  refine ⟨{ oldDense := A
            oldDense_dense := hA
            ccc := hC
            nontrivial := inferInstance
            knaster := hG
            generators := X
            generators_generate := hX
            element := u
            labels := labels
            pieces := pieces
            pieces_mem := fun n ↦ (a n.val).property
            pieces_positive := fun n ↦ n.property
            pieces_le := fun n ↦ ha_le n.val
            pieces_disjoint := ?_
            pieces_maximal := hmax }, rfl, rfl, rfl⟩
  intro m n hmn
  exact ha_disj (fun he ↦ hmn (Subtype.ext he))

end Paper
