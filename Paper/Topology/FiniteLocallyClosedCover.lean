import Mathlib.Basic.Finite.Defs
import Mathlib.Topology.Defs.Basic
import Paper.Topology.LocallyClosedNowhereDense

/-!
# Finite locally closed covers

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.7, first assertion,
page 68. A finite locally closed cover of a nonempty topological space has a member
with nonempty interior. Local closedness and interior are taken in the ambient space.
-/

namespace Paper

universe u v

/-- A finite locally closed cover of a nonempty space has a member with nonempty interior.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.7, first assertion,
page 68, with the proof in its first paragraph.

Proof: If a locally closed set is written as `A = O ∩ F`, where `O` is open and `F`
is closed, then `closure A ⊆ F`, and hence `A = O ∩ closure A`. If `closure A`
contains a nonempty open set `B`, choose a point of `B`. As it lies in `closure A`,
its open neighborhood `B` meets `A`. Thus `B ∩ O` is nonempty and open, and it is
contained in `closure A ∩ O = A`. Consequently, if `A` has empty interior, its
closure also has empty interior.

Suppose every member of the cover has empty interior. For each index `j`, the set
`D j = (closure (A j))ᶜ` is open and dense: any nonempty open set disjoint from it
would be contained in `closure (A j)`, contradicting empty interior of that closure.
Starting with the nonempty open whole space, intersect successively with these
finitely many open dense sets. Density makes each intersection nonempty, and openness
allows the next step. A point of the final intersection lies in none of the closures,
and therefore in none of the `A j`, contradicting the cover.
-/
theorem exists_nonempty_interior_of_finite_locally_closed_cover
    {X : Type u} [TopologicalSpace X] [Nonempty X] {J : Type v} [Finite J]
    (A : J → Set X) (hA : ∀ j, IsLocallyClosed (A j))
    (hcover : (⋃ j, A j) = Set.univ) : ∃ j, (interior (A j)).Nonempty := by
  by_contra h
  have hnd : ∀ j, IsNowhereDense (A j) := by
    intro j
    apply (hA j).isNowhereDense_of_interior_eq_empty
    exact Set.not_nonempty_iff_eq_empty.mp (fun hj ↦ h ⟨j, hj⟩)
  have hnd_union := IsNowhereDense.iUnion hnd
  rw [hcover, IsNowhereDense, closure_univ, interior_univ] at hnd_union
  exact Set.univ_nonempty.ne_empty hnd_union

end Paper
