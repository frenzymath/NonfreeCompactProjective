import Mathlib.Data.Finset.Lattice.Fold

universe u v w

namespace Paper

/-- Group a finite meet by the fibers of a label map, allowing repeated labels.

Source: grouping by copy in Lemma 7.13, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The original meet is below each entry of every fiber. In the reverse
direction, the grouped meet is below the fiber at the label of any original
entry, hence below that entry. Empty finite sets have top on both sides. -/
lemma finset_inf_fibers {α : Type u} {β : Type v} {γ : Type w} [DecidableEq β]
    [SemilatticeInf γ] [OrderTop γ]
    (F : Finset α) (f : α → β) (g : α → γ) :
    F.inf g = (F.image f).inf (fun m : β ↦ (F.filter (fun a ↦ f a = m)).inf g) := by
  classical
  apply le_antisymm
  · refine Finset.le_inf ?_
    intro m hm
    refine Finset.le_inf ?_
    intro a ha
    exact Finset.inf_le (Finset.mem_filter.mp ha |>.1)
  · refine Finset.le_inf ?_
    intro a ha
    have himg : f a ∈ F.image f := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hg :
        (F.image f).inf (fun m : β ↦ (F.filter (fun a ↦ f a = m)).inf g) ≤
          (F.filter (fun a' ↦ f a' = f a)).inf g :=
      Finset.inf_le (s := F.image f)
        (f := fun m : β ↦ (F.filter (fun a ↦ f a = m)).inf g) himg
    calc
      (F.image f).inf (fun m : β ↦ (F.filter (fun a ↦ f a = m)).inf g) ≤
          (F.filter (fun a' ↦ f a' = f a)).inf g := hg
      _ ≤ g a := Finset.inf_le (Finset.mem_filter.mpr ⟨ha, rfl⟩)

end Paper
