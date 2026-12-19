import Paper.CategoryTheory.FreeCondensedFiniteCoproducts

/-!
# The bounded free condensed group on an empty test space

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 10.2--10.4,
pp. 66--67, and the finite-disjoint-union formula following Definition 10.4.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace Paper

/-- The bounded free condensed group on any empty test space is zero.

Source: Definitions 10.2--10.4 and the finite-disjoint-union formula,
pp. 66--67 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The finite coproduct of the empty family is an empty test space, and
its free condensed group is zero by the empty-family case of the finite
coproduct theorem. Any two empty spaces are homeomorphic: the maps are the
unique functions, continuous because their domains are empty, and their
composites equal the identities by empty elimination. Lift this homeomorphism
to the full bounded subcategory and apply the free functor. Transporting
the zero-object property along this isomorphism proves the assertion.
-/
theorem freeCondensedAbelian_isZero_of_isEmpty
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (T : TestSpaceCategory κ) [IsEmpty (T.obj : Type u)] :
    IsZero (freeCondensedAbelian hκ T) := by
  let Y : Empty → TestSpaceCategory κ := fun j ↦ Empty.elim j
  let W := testSpaceFiniteCoproduct hκ Y
  have : IsEmpty (W.obj : Type u) :=
    ⟨fun w ↦ isEmptyElim ((finiteCoproductIndexEquiv.{u, 0} Empty) w.1)⟩
  let e : T ≅ W := (BoundedTestSpace κ).isoMk
    (CompHausLike.isoOfHomeo Homeomorph.empty)
  exact (freeCondensedFiniteCoproduct_isZero_of_isEmpty hκ Y).of_iso
    ((freeCondensedFunctor hκ).mapIso e)

end Paper
