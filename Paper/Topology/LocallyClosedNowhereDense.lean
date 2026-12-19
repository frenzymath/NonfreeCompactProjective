import Mathlib.Topology.GDelta.Basic

/-!
# Locally closed sets with empty interior

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 10.7,
first paragraph, page 68. A locally closed set with empty interior is nowhere dense.
-/

universe u

/-- A locally closed set with empty interior is nowhere dense.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 10.7,
first paragraph, page 68.

Write `A = U ∩ F` with `U` open and `F` closed. Then `closure A ⊆ F`, so
`U ∩ interior (closure A)` is an open subset of `A`, and thus lies in its empty
interior. In particular, no point of `A` is in `interior (closure A)`. This is
equivalent to nowhere density: if that interior were nonempty, it would be a
nonempty open set meeting `closure A` and therefore meeting `A`, a contradiction.
-/
theorem IsLocallyClosed.isNowhereDense_of_interior_eq_empty
    {X : Type u} [TopologicalSpace X] {A : Set X}
    (hA : IsLocallyClosed A) (hinterior : interior A = ∅) : IsNowhereDense A := by
  rcases hA with ⟨U, F, hU, hF, rfl⟩
  rw [isNowhereDense_iff_disjoint, Set.disjoint_left]
  intro x hx hxinterior
  have hsub : U ∩ interior (closure (U ∩ F)) ⊆ U ∩ F :=
    Set.inter_subset_inter_right U
      (interior_subset.trans (closure_minimal Set.inter_subset_right hF))
  have hx' : x ∈ interior (U ∩ F) :=
    interior_maximal hsub (hU.inter isOpen_interior) ⟨hx.1, hxinterior⟩
  simp [hinterior] at hx'
