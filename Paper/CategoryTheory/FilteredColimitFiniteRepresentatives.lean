import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Common representatives for finite families

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Proposition 10.9,
p. 69.  The finite-stage argument is stated for arbitrary type-valued diagrams.
-/

universe v w

open CategoryTheory CategoryTheory.Limits

namespace Paper

/-- Finitely many elements of filtered colimits have representatives at a common stage.

Source: Proposition 10.9, p. 69.  Choose a representative for each element by
joint surjectivity of the colimit cocone.  Filteredness gives a common target
for their finitely many stages; the cocone equations identify the transported
representatives with the original elements.  This also works for an empty
family, since a filtered category is nonempty.
-/
theorem filteredColimit_finite_representatives
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {I : Type w} [Finite I] (D : I → J ⥤ Type v)
    (c : ∀ i, Cocone (D i)) (hc : ∀ i, IsColimit (c i))
    (x : ∀ i, (c i).pt) :
    ∃ (j : J) (y : ∀ i, (D i).obj j), ∀ i, (c i).ι.app j (y i) = x i := by
  classical
  let := Fintype.ofFinite I
  choose j y hy using fun i ↦ Types.jointly_surjective_of_isColimit (hc i) (x i)
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let f : ∀ i, j i ⟶ k := fun i ↦ (hk (by simp)).some
  refine ⟨k, fun i ↦ (D i).map (f i) (y i), fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom ((c i).w (f i)) (y i)).trans (hy i)

end Paper
