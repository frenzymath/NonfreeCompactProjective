import Paper.Tree.CutOrderRecord

/-!
# Every element has one of the three cut-order records

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Every element has one of the three cut-order records.
Source: Lemma 4.14, p. 29, “The record at the first exit”.

Proof: name the element if it is in the cut. Otherwise, if the set of larger cut
members is nonempty, take its minimum in the well-order and name it. If it is empty,
use case two with no parameter. The minimum belongs to that set and is below every
other member of it, giving exactly the case-one specification. -/
theorem exists_cutOrderRecord {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (A : Set α) (x : α) : ∃ c : Fin 3, ∃ p : Option A, CutOrderRecord A x c p := by
  classical
  by_cases hx : x ∈ A
  · exact ⟨0, some ⟨x, hx⟩, Or.inl ⟨rfl, hx, rfl⟩⟩
  · by_cases h : ∃ y : A, x < y.val
    · let S : Set α := {y | y ∈ A ∧ x < y}
      have hS : S.Nonempty := by obtain ⟨y, hy⟩ := h; exact ⟨y.val, y.property, hy⟩
      let d := WellFoundedLT.min S hS
      have hd : d ∈ A ∧ x < d := wellFounded_lt.min_mem S hS
      refine ⟨1, some ⟨d, hd.1⟩, Or.inr (Or.inl ⟨rfl, hx, ⟨d, hd.1⟩, rfl,
        hd.2, ?_⟩)⟩
      intro y hy
      exact WellFoundedLT.min_le (show y.val ∈ S from ⟨y.property, hy⟩)
    · refine ⟨2, none, Or.inr (Or.inr ⟨rfl, rfl, hx, ?_⟩)⟩
      intro y hy
      exact h ⟨y, hy⟩

end Paper
