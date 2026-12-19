import Mathlib.Data.Finset.Lattice.Fold

universe u v w

namespace Paper

/-- Entries above the restricting bound can be discarded from a finite infimum.

Source: elimination of inputs from other pieces in Lemma 7.13, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The full infimum is below every retained entry. Conversely, the
restricted filtered infimum is below each retained entry, and its bound is
below every discarded entry. Both inequalities follow by the infimum bounds. -/
lemma inf_finset_inf_filter {α : Type u} {B : Type v}
    [SemilatticeInf B] [OrderTop B] (q : B) (F : Finset α) (f : α → B)
    (P : α → Prop) [DecidablePred P] (h : ∀ a ∈ F, ¬P a → q ≤ f a) :
    q ⊓ F.inf f = q ⊓ (F.filter P).inf f := by
  apply le_antisymm
  · refine le_inf inf_le_left (Finset.le_inf fun a ha ↦ ?_)
    exact inf_le_right.trans (Finset.inf_le (Finset.mem_filter.mp ha).1)
  · refine le_inf inf_le_left (Finset.le_inf fun a ha ↦ ?_)
    by_cases hp : P a
    · exact inf_le_right.trans (Finset.inf_le (Finset.mem_filter.mpr ⟨ha,hp⟩))
    · exact inf_le_left.trans (h a ha hp)

end Paper
