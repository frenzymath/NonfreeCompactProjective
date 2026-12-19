import Paper.CategoryTheory.GlobalCondensed
import Paper.CategoryTheory.FreePreservation

/-!
# Explicit representatives and maps for global free condensed groups

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.4,
pp. 67--68, Proposition 10.16 and the assembly paragraph of §10.5, p. 73.
Every compact Hausdorff space is assigned its own larger strong-limit bound.
Maps are the bounded free maps at a common larger bound, conjugated by the
canonical free-object comparisons. No category data are supplied by a proof hole.
-/

universe u

open CategoryTheory

namespace Paper

noncomputable section

/-- A strong-limit bound above two given cardinals; Definition 10.1 and §10.5.
The underlying existence theorem uses the power-set iteration from the paper. -/
def globalFreeCommonBound (κ μ : Cardinal.{u}) : Cardinal.{u} :=
  Classical.choose (exists_uncountableStrongLimit_gt (max κ μ))

/-- The chosen common bound is uncountable and strong-limit; Definition 10.1.
Proof: this is the first component of its defining existence witness. -/
theorem globalFreeCommonBound_strongLimit (κ μ : Cardinal.{u}) :
    IsUncountableStrongLimit (globalFreeCommonBound κ μ) :=
  (Classical.choose_spec (exists_uncountableStrongLimit_gt (max κ μ))).1

/-- The common bound is strictly above its first input; §10.5, p. 73.
Proof: compose `κ ≤ max κ μ` with the chosen strict inequality. -/
theorem globalFreeCommonBound_left (κ μ : Cardinal.{u}) :
    κ < globalFreeCommonBound κ μ :=
  lt_of_le_of_lt (le_max_left κ μ)
    (Classical.choose_spec (exists_uncountableStrongLimit_gt (max κ μ))).2

/-- The common bound is strictly above its second input; §10.5, p. 73.
Proof: compose `μ ≤ max κ μ` with the chosen strict inequality. -/
theorem globalFreeCommonBound_right (κ μ : Cardinal.{u}) :
    μ < globalFreeCommonBound κ μ :=
  lt_of_le_of_lt (le_max_right κ μ)
    (Classical.choose_spec (exists_uncountableStrongLimit_gt (max κ μ))).2

/-- The bounded free functor, viewed in the global category; Definition 10.4
and §10.5, p. 73. The bound is a parameter, not a global size restriction. -/
def globalFreeAtBound (κ : Cardinal.{u}) (hκ : IsUncountableStrongLimit κ) :
    TestSpaceCategory κ ⥤ GlobalCondensedCategory.{u} :=
  freeCondensedFunctor hκ ⋙ globalCondensedInclusion κ hκ

/-- The canonical free-object enlargement; Proposition 10.16, p. 73.
The bounded comparison is the adjoint transpose of `[id_X]`. This normalization
is needed for coherent maps; an arbitrary choice of an object isomorphism
would not suffice. -/
def globalFreeEnlargeIso {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) (X : TestSpaceCategory κ) :
    (globalFreeAtBound κ hκ).obj X ≅
      (globalFreeAtBound μ hμ).obj ((boundedSiteInclusion h.le).obj X) :=
  (globalCondensedExtensionIso hκ hμ h).app (freeCondensedAbelian hκ X) ≪≫
    (globalCondensedInclusion μ hμ).mapIso
      (freeCondensedExtensionIso hκ hμ h
        (globalBoundedExtension hκ hμ h) (globalBoundedRestriction hκ hμ h)
        (globalBoundedExtensionAdjunction hκ hμ h)
        (globalBoundedRestrictionIso hκ hμ h) X)

/-- Identify the bounded free objects on the same space at any two bounds.
Source: §10.5, p. 73. Enlarge both to the specified common strong-limit bound
and use their identity-generator-normalized comparisons there. -/
def globalFreeBoundComparison {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (X : CompHaus.{u}) (hXκ : Cardinal.mk X < κ) (hXμ : Cardinal.mk X < μ) :
    (globalFreeAtBound κ hκ).obj ⟨X, hXκ⟩ ≅
      (globalFreeAtBound μ hμ).obj ⟨X, hXμ⟩ :=
  globalFreeEnlargeIso hκ (globalFreeCommonBound_strongLimit κ μ)
      (globalFreeCommonBound_left κ μ) ⟨X, hXκ⟩ ≪≫
    (globalFreeEnlargeIso hμ (globalFreeCommonBound_strongLimit κ μ)
      (globalFreeCommonBound_right κ μ) ⟨X, hXμ⟩).symm

/-- A separate admissible bound for each space; Definitions 10.1 and 10.4.
In particular, the input space has no predetermined cardinality restriction. -/
def globalFreeBound (X : CompHaus.{u}) : Cardinal.{u} :=
  Classical.choose (exists_uncountableStrongLimit_gt (Cardinal.mk X))

/-- The chosen bound is uncountable strong-limit; Definition 10.1.
Proof: project the chosen existence witness. -/
theorem globalFreeBound_strongLimit (X : CompHaus.{u}) :
    IsUncountableStrongLimit (globalFreeBound X) :=
  (Classical.choose_spec (exists_uncountableStrongLimit_gt (Cardinal.mk X))).1

/-- The chosen bound strictly contains the space, including the empty space.
Source: Definitions 10.1 and 10.4. Proof: project the chosen witness. -/
theorem globalFreeBound_contains (X : CompHaus.{u}) :
    Cardinal.mk X < globalFreeBound X :=
  (Classical.choose_spec (exists_uncountableStrongLimit_gt (Cardinal.mk X))).2

/-- The bounded test-space representative at the chosen bound;
source: Definitions 10.1, 10.2 and 10.4. -/
def globalFreeBoundedSpace (X : CompHaus.{u}) : TestSpaceCategory (globalFreeBound X) :=
  ⟨X, globalFreeBound_contains X⟩

/-- The global free object, with explicit bounded free sheaf data;
source: Definition 10.4 and §10.5, p. 73. -/
def globalFreeObject (X : CompHaus.{u}) : GlobalCondensedCategory.{u} :=
  (globalFreeAtBound (globalFreeBound X) (globalFreeBound_strongLimit X)).obj
    (globalFreeBoundedSpace X)

/-- Compare the chosen representative with the free object at any admissible
bound; source: Proposition 10.16 and §10.5, p. 73. -/
def globalFreeComparison {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (X : TestSpaceCategory κ) :
    globalFreeObject X.obj ≅ (globalFreeAtBound κ hκ).obj X :=
  globalFreeBoundComparison (globalFreeBound_strongLimit X.obj) hκ X.obj
    (globalFreeBound_contains X.obj) X.property

set_option backward.isDefEq.respectTransparency false in
/-- A continuous map acts by its bounded free map at a common larger bound.
Source: Definition 10.4 and §10.5, p. 73. This is explicit morphism data in
the localization, with no choice of an unspecified map. -/
def globalFreeMap {X Y : CompHaus.{u}} (f : X ⟶ Y) :
    globalFreeObject X ⟶ globalFreeObject Y :=
  let κ := globalFreeCommonBound (globalFreeBound X) (globalFreeBound Y)
  let hκ := globalFreeCommonBound_strongLimit (globalFreeBound X) (globalFreeBound Y)
  let hX := globalFreeCommonBound_left (globalFreeBound X) (globalFreeBound Y)
  let hY := globalFreeCommonBound_right (globalFreeBound X) (globalFreeBound Y)
  let eX := globalFreeEnlargeIso (globalFreeBound_strongLimit X) hκ hX
    (globalFreeBoundedSpace X)
  let eY := globalFreeEnlargeIso (globalFreeBound_strongLimit Y) hκ hY
    (globalFreeBoundedSpace Y)
  let Xκ := (boundedSiteInclusion hX.le).obj (globalFreeBoundedSpace X)
  let Yκ := (boundedSiteInclusion hY.le).obj (globalFreeBoundedSpace Y)
  let fκ : Xκ ⟶ Yκ := ObjectProperty.homMk (X := Xκ) (Y := Yκ) f
  eX.hom ≫ (globalFreeAtBound κ hκ).map fκ ≫ eY.inv

end

end Paper
