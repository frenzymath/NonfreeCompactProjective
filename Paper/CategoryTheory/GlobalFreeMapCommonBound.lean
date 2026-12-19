import Paper.CategoryTheory.GlobalFreeEnlargementTrans
import Paper.CategoryTheory.GlobalFreeEnlargementNaturality

/-! # Global free map agrees with its expression at any sufficiently large bound

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The explicit global free map agrees with its expression at any bound
above the common bound used in its definition. Source: Definition 10.4
and §10.5, pp. 67 and 73. Proof: factor the enlargement at the target
through that common bound, cancel its inverse, use naturality there, and
combine the two source enlargements by transitivity. -/
theorem globalFreeMap_to_common {X Y : CompHaus.{u}} (f : X ⟶ Y)
    {ν : Cardinal.{u}} (hν : IsUncountableStrongLimit ν)
    (h : globalFreeCommonBound (globalFreeBound X) (globalFreeBound Y) < ν) :
    globalFreeMap f ≫
      (globalFreeEnlargeIso (globalFreeBound_strongLimit Y) hν
        ((globalFreeCommonBound_right (globalFreeBound X) (globalFreeBound Y)).trans h)
        (globalFreeBoundedSpace Y)).hom =
      (globalFreeEnlargeIso (globalFreeBound_strongLimit X) hν
        ((globalFreeCommonBound_left (globalFreeBound X) (globalFreeBound Y)).trans h)
        (globalFreeBoundedSpace X)).hom ≫
      (globalFreeAtBound ν hν).map
        (ObjectProperty.homMk (X := ⟨X, (globalFreeBound_contains X).trans
          ((globalFreeCommonBound_left _ _).trans h)⟩)
          (Y := ⟨Y, (globalFreeBound_contains Y).trans
            ((globalFreeCommonBound_right _ _).trans h)⟩) f) := by
  let μ := globalFreeCommonBound (globalFreeBound X) (globalFreeBound Y)
  let hμ := globalFreeCommonBound_strongLimit (globalFreeBound X) (globalFreeBound Y)
  let hX := globalFreeCommonBound_left (globalFreeBound X) (globalFreeBound Y)
  let hY := globalFreeCommonBound_right (globalFreeBound X) (globalFreeBound Y)
  let Xμ := (boundedSiteInclusion hX.le).obj (globalFreeBoundedSpace X)
  let Yμ := (boundedSiteInclusion hY.le).obj (globalFreeBoundedSpace Y)
  let fμ : Xμ ⟶ Yμ := ObjectProperty.homMk f
  rw [← globalFreeEnlargeIso_trans (globalFreeBound_strongLimit Y) hμ hν hY h]
  change ((globalFreeEnlargeIso (globalFreeBound_strongLimit X) hμ hX _).hom ≫
    (globalFreeAtBound μ hμ).map fμ ≫
      (globalFreeEnlargeIso (globalFreeBound_strongLimit Y) hμ hY _).inv) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [globalFreeEnlargeIso_naturality hμ hν h fμ]
  rw [← Category.assoc, globalFreeEnlargeIso_trans]
  rfl

end

end Paper
