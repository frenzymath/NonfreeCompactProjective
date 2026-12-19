import Paper.CategoryTheory.GlobalFreeNaturality
import Paper.CategoryTheory.GlobalFreeEmpty

/-!
# The global free condensed abelian group functor

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.4 and
§10.5, pp. 67 and 73--74. The domain is all of `CompHaus`, with a separate
admissible strong-limit bound chosen for each object. The bounded free sheaf
and bounded maps give the explicit data. Their comparison theorem supplies
functoriality and a natural isomorphism at every admissible bound.
-/

universe u

open CategoryTheory

namespace Paper

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The global free functor of §10.5, p. 73, constructed from Definition 10.4.
Its laws follow by transporting the bounded functor laws through the specified
comparison at a bound containing the finitely many spaces involved. -/
def globalFreeCondensedFunctor : CompHaus.{u} ⥤ GlobalCondensedCategory.{u} where
  obj := globalFreeObject
  map := globalFreeMap
  map_id X := by
    let hκ := globalFreeBound_strongLimit X
    let Xκ := globalFreeBoundedSpace X
    apply (cancel_mono (globalFreeComparison hκ Xκ).hom).mp
    have h := globalFreeMap_comparison hκ (𝟙 Xκ)
    dsimp only [Xκ, globalFreeBoundedSpace] at h ⊢
    simpa only [CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom,
      Category.comp_id, Category.id_comp] using h
  map_comp {X Y Z} f g := by
    let κ := globalFreeCommonBound (Cardinal.mk X) (max (Cardinal.mk Y) (Cardinal.mk Z))
    let hκ := globalFreeCommonBound_strongLimit
      (Cardinal.mk X) (max (Cardinal.mk Y) (Cardinal.mk Z))
    let Xκ : TestSpaceCategory κ := ⟨X, globalFreeCommonBound_left _ _⟩
    let Yκ : TestSpaceCategory κ := ⟨Y, lt_of_le_of_lt (le_max_left _ _)
      (globalFreeCommonBound_right (Cardinal.mk X) (max (Cardinal.mk Y) (Cardinal.mk Z)))⟩
    let Zκ : TestSpaceCategory κ := ⟨Z, lt_of_le_of_lt (le_max_right _ _)
      (globalFreeCommonBound_right (Cardinal.mk X) (max (Cardinal.mk Y) (Cardinal.mk Z)))⟩
    let fκ : Xκ ⟶ Yκ := ObjectProperty.homMk f
    let gκ : Yκ ⟶ Zκ := ObjectProperty.homMk g
    have hf := globalFreeMap_comparison hκ fκ
    have hg := globalFreeMap_comparison hκ gκ
    have hfg := globalFreeMap_comparison hκ (fκ ≫ gκ)
    change globalFreeMap f ≫ (globalFreeComparison hκ Yκ).hom =
      (globalFreeComparison hκ Xκ).hom ≫ (globalFreeAtBound κ hκ).map fκ at hf
    change globalFreeMap g ≫ (globalFreeComparison hκ Zκ).hom =
      (globalFreeComparison hκ Yκ).hom ≫ (globalFreeAtBound κ hκ).map gκ at hg
    apply (cancel_mono (globalFreeComparison hκ Zκ).hom).mp
    calc
      globalFreeMap (f ≫ g) ≫ (globalFreeComparison hκ Zκ).hom =
          (globalFreeComparison hκ Xκ).hom ≫ (globalFreeAtBound κ hκ).map (fκ ≫ gκ) := hfg
      _ = (globalFreeComparison hκ Xκ).hom ≫
          ((globalFreeAtBound κ hκ).map fκ ≫ (globalFreeAtBound κ hκ).map gκ) := by
        rw [CategoryTheory.Functor.map_comp]
      _ = (globalFreeMap f ≫ (globalFreeComparison hκ Yκ).hom) ≫
          (globalFreeAtBound κ hκ).map gκ := by rw [← Category.assoc, ← hf]
      _ = (globalFreeMap f ≫ globalFreeMap g) ≫
          (globalFreeComparison hκ Zκ).hom := by rw [Category.assoc, ← hg, Category.assoc]

/-- The global free condensed abelian group `Z[X]`, for every compact Hausdorff
space `X`; Definition 10.4 and §10.5, pp. 67 and 73. There is no fixed-bound
hypothesis, and its representative is the actual bounded free sheaf. -/
abbrev globalFreeCondensedAbelian (X : CompHaus.{u}) : GlobalCondensedCategory.{u} :=
  globalFreeCondensedFunctor.obj X

/-- The induced global map; Definition 10.4 and §10.5, pp. 67 and 73. -/
abbrev globalFreeCondensedMap {X Y : CompHaus.{u}} (f : X ⟶ Y) :
    globalFreeCondensedAbelian X ⟶ globalFreeCondensedAbelian Y :=
  globalFreeCondensedFunctor.map f

set_option backward.isDefEq.respectTransparency false in
/-- The global free functor restricts to the actual bounded free functor at
any uncountable strong-limit bound; source: Proposition 10.16 and §10.5,
p. 73. Its components are the specified generator-normalized comparisons.
Naturality is exactly `globalFreeMap_comparison`. -/
def globalFreeCondensedAtBoundIso {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) :
    (BoundedTestSpace κ).ι ⋙ globalFreeCondensedFunctor ≅ globalFreeAtBound κ hκ :=
  NatIso.ofComponents (globalFreeComparison hκ)
    (fun f => globalFreeMap_comparison hκ f)

/-- Identify `Z[X]` with its bounded free representative at any admissible
bound; Proposition 10.16 and §10.5, p. 73. This includes the empty space. -/
def globalFreeCondensedIso {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (X : CompHaus.{u}) (hX : Cardinal.mk X < κ) :
    globalFreeCondensedAbelian X ≅
      (globalCondensedInclusion κ hκ).obj (freeCondensedAbelian hκ ⟨X, hX⟩) :=
  (globalFreeCondensedAtBoundIso hκ).app ⟨X, hX⟩

/-- Any two bounded free representatives are canonically identified, by
comparison with the same global free object; source: §10.5, p. 73.
The comparison is natural because both constituent comparisons are natural. -/
def globalFreeCondensedBoundIndependence {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (X : CompHaus.{u}) (hXκ : Cardinal.mk X < κ) (hXμ : Cardinal.mk X < μ) :
    (globalCondensedInclusion κ hκ).obj (freeCondensedAbelian hκ ⟨X, hXκ⟩) ≅
      (globalCondensedInclusion μ hμ).obj (freeCondensedAbelian hμ ⟨X, hXμ⟩) :=
  (globalFreeCondensedIso hκ X hXκ).symm ≪≫ globalFreeCondensedIso hμ X hXμ

/-- The empty-space edge case of the global free object; Definitions 10.2--10.4
and §10.5, pp. 66--67 and 73. Proof: the underlying object is the explicit
representative of `globalFreeObject_isZero_of_isEmpty`. -/
theorem globalFreeCondensed_isZero_of_isEmpty (X : CompHaus.{u}) [IsEmpty X] :
    CategoryTheory.Limits.IsZero (globalFreeCondensedAbelian X) :=
  globalFreeObject_isZero_of_isEmpty X

end

end Paper
