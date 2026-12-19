import Mathlib.CategoryTheory.Sites.IsSheafFor
import Paper.Topology.TestSpaceOverlap

universe u v w

open CategoryTheory Opposite

namespace Paper

/-- Matching on the explicit bounded overlaps is equivalent to presieve compatibility.

Source: Definition 10.2, p. 66 of `literature/nonfree_tree_algebra_lecture.pdf`.
The forward implication tests compatibility on the two overlap projections.
For the reverse implication, any pair of arrows with equal composites factors
through the explicit compact Hausdorff pullback. Restricting the overlap
identity along this lift gives compatibility by functoriality.
-/
theorem overlapCompatibility_iff {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (P : (TestSpaceCategory κ)ᵒᵖ ⥤ Type w)
    {J : Type v} {U : TestSpaceCategory κ} {Uj : J → TestSpaceCategory κ}
    (q : ∀ j, Uj j ⟶ U) (m : ∀ j, P.obj (op (Uj j))) :
    Presieve.Arrows.Compatible P q m ↔
      ∀ j k,
        P.map (testSpaceOverlapFst hκ (q j) (q k)).op (m j) =
          P.map (testSpaceOverlapSnd hκ (q j) (q k)).op (m k) := by
  constructor
  · intro hm j k
    apply hm j k (testSpaceOverlap hκ (q j) (q k))
    apply ObjectProperty.hom_ext
    exact CompHausLike.pullback.condition (q j).hom (q k).hom
  · intro hm j k Z a b hab
    let l : Z ⟶ testSpaceOverlap hκ (q j) (q k) :=
      ObjectProperty.homMk
        (CompHausLike.pullback.lift (q j).hom (q k).hom a.hom b.hom
          (congrArg (fun f : Z ⟶ U ↦ f.hom) hab))
    have hl₁ : l ≫ testSpaceOverlapFst hκ (q j) (q k) = a := rfl
    have hl₂ : l ≫ testSpaceOverlapSnd hκ (q j) (q k) = b := rfl
    have h := congrArg (P.map l.op) (hm j k)
    simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hl₁, hl₂] using h

end Paper
