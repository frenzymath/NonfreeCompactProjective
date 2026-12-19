import Mathlib.Data.Finset.Lattice.Fold

universe u v w

namespace Paper

/-- Meeting with a finite infimum depends only on the restrictions of its entries.

Source: the interval-restriction calculation in Lemma 7.13, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Each restricted infimum lies below the common bound and below every
restricted entry of the other infimum. Apply the finite-infimum universal
property in both directions. This includes the empty finite set. -/
lemma inf_finset_inf_congr {α : Type u} {B : Type v}
    [SemilatticeInf B] [OrderTop B] (q : B) (F : Finset α) (f g : α → B)
    (h : ∀ a ∈ F, q ⊓ f a = q ⊓ g a) :
    q ⊓ F.inf f = q ⊓ F.inf g := by
  apply le_antisymm
  · refine le_inf inf_le_left (Finset.le_inf fun a ha ↦ ?_)
    exact ((inf_le_inf_left q (Finset.inf_le ha)).trans_eq (h a ha)).trans inf_le_right
  · refine le_inf inf_le_left (Finset.le_inf fun a ha ↦ ?_)
    exact ((inf_le_inf_left q (Finset.inf_le ha)).trans_eq (h a ha).symm).trans inf_le_right

end Paper
