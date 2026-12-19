import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Common transitions for finite families of equalities

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Proposition 10.9,
p. 69.  The finite-stage argument is stated for arbitrary type-valued diagrams.
-/

universe v w

open CategoryTheory CategoryTheory.Limits

namespace Paper

/-- Finitely many equalities in filtered colimits hold after one common transition.

Source: Proposition 10.9, p. 69.  Equality of two representatives from one
stage holds after some transition, by the filtered-colimit equality criterion.
Choose such a transition for each equality.  Mathlib's `IsFiltered.wideSpan`
completes this finite family of arrows to a commutative cocone.  Applying the
diagrams to its triangles transports all equalities along the common arrow.
-/
theorem filteredColimit_finite_equalities
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {I : Type w} [Finite I] (D : I → J ⥤ Type v)
    (c : ∀ i, Cocone (D i)) (hc : ∀ i, IsColimit (c i))
    {j : J} (x y : ∀ i, (D i).obj j)
    (h : ∀ i, (c i).ι.app j (x i) = (c i).ι.app j (y i)) :
    ∃ (k : J) (f : j ⟶ k), ∀ i, (D i).map f (x i) = (D i).map f (y i) := by
  classical
  choose k f hf using fun i ↦
    (Types.FilteredColimit.isColimit_eq_iff' (hc i) (x i) (y i)).mp (h i)
  obtain ⟨l, g, t, ht⟩ := IsFiltered.wideSpan f
  refine ⟨l, g, fun i ↦ ?_⟩
  rw [← ht i]
  simpa using congrArg ((D i).map (t i)) (hf i)

end Paper
