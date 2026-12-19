import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Whiskering
import Paper.CategoryTheory.BoundedCondensed
import Paper.CategoryTheory.AbelianSheafification

universe u

namespace Paper

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

/-- The free abelian presheaf on a bounded test space, with an auxiliary
coefficient universe lift.  At `U` it is the ordinary free group on
`Hom(U,Y)`, and restriction is precomposition. -/
noncomputable def freePresheafFunctor {κ : Cardinal.{u}} :
    TestSpaceCategory κ ⥤
      ((TestSpaceCategory κ)ᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  uliftYoneda.{u+1} ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free

/-- The raw free abelian presheaf `F_Y`. -/
noncomputable abbrev freePresheaf {κ : Cardinal.{u}}
    (Y : TestSpaceCategory κ) :
    (TestSpaceCategory κ)ᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  (freePresheafFunctor (κ := κ)).obj Y

/-- Sheafification of the free abelian presheaf, denoted `Z[Y]` in the paper. -/
noncomputable def freeCondensedFunctor {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) :
    TestSpaceCategory κ ⥤
      Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} := by
  letI : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  exact
    freePresheafFunctor (κ := κ) ⋙
      presheafToSheaf (generatedTopology κ hκ.1.le) AddCommGrpCat

/-- The free condensed abelian group `Z[Y]`. -/
noncomputable abbrev freeCondensedAbelian {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ) :
    Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
  (freeCondensedFunctor hκ).obj Y

/-- The map `Z[h]` induced by postcomposition with a continuous map `h`. -/
noncomputable abbrev freeCondensedMap {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    {Y Y' : TestSpaceCategory κ} (h : Y ⟶ Y') :
    freeCondensedAbelian hκ Y ⟶ freeCondensedAbelian hκ Y' :=
  (freeCondensedFunctor hκ).map h

/-- The identity law for the induced maps, from the functoriality in Definition 10.4. -/
@[simp] theorem freeCondensedMap_id {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ) :
    freeCondensedMap hκ (𝟙 Y) = 𝟙 (freeCondensedAbelian hκ Y) := by
  exact (freeCondensedFunctor hκ).map_id Y

/-- The composition law for the induced maps, from the functoriality in Definition 10.4. -/
@[simp] theorem freeCondensedMap_comp {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    {Y₀ Y₁ Y₂ : TestSpaceCategory κ}
    (g : Y₀ ⟶ Y₁) (h : Y₁ ⟶ Y₂) :
    freeCondensedMap hκ (g ≫ h) =
      freeCondensedMap hκ g ≫ freeCondensedMap hκ h := by
  exact (freeCondensedFunctor hκ).map_comp g h

/--
The bracket `[f]` is the image of the free generator `f : U ⟶ Y` under the
sheafification unit.  In the auxiliary coefficient universe the generator is
represented by `ULift.up f`.  For a point, take `U` to be the singleton test
space; no injectivity of the sheafification unit is asserted.
-/
noncomputable def freeCondensedBracket {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (Y U : TestSpaceCategory κ) (f : U ⟶ Y) :
    (freeCondensedAbelian hκ Y).obj.obj (Opposite.op U) := by
  letI : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  exact
    (toSheafify (generatedTopology κ hκ.1.le)
      (freePresheaf (κ := κ) Y)).app (Opposite.op U)
      (FreeAbelianGroup.of (ULift.up f))

end
end Paper
