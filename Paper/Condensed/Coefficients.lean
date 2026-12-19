import Mathlib

/-!
# Coefficients for Mathlib condensed abelian groups

Mathlib defines `CondensedAb.{u}` using modules over `ULift.{u+1} ℤ`.
Forgetting this unique module structure gives an equivalence with
`AddCommGrpCat.{u+1}`-valued coherent sheaves on `CompHaus.{u}`.
This changes coefficients, not the site or the universe of section groups.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace Paper

/-- The forgetful functor on the coefficients is an equivalence. -/
noncomputable instance :
    (forget₂ (ModuleCat.{u+1} (ULift.{u+1} ℤ)) AddCommGrpCat).IsEquivalence := by
  change (ModuleCat.restrictScalars (ULift.ringEquiv.symm.toRingHom :
    ℤ →+* ULift.{u+1} ℤ) ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat).IsEquivalence
  infer_instance

abbrev compHausAbelianSheafProperty :
    ObjectProperty (CompHausᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  Presheaf.IsSheaf (coherentTopology CompHaus)

instance : compHausAbelianSheafProperty.IsClosedUnderIsomorphisms where
  of_iso e hX := (Presheaf.isSheaf_of_iso_iff e.symm).mpr hX

/-- The coefficient equivalence, restricted to the full categories of coherent sheaves.
Its forward functor is definitionally `sheafCompose _ (forget₂ _ AddCommGrpCat)`. -/
def condensedAbGroupEquivalence : CondensedAb.{u} ≌ Condensed.{u} AddCommGrpCat.{u+1} :=
  (Functor.asEquivalence (forget₂ (ModuleCat (ULift ℤ)) AddCommGrpCat)).congrRight
    |>.congrFullSubcategory (by
      funext P
      apply propext
      exact (Presheaf.isSheaf_iff_isSheaf_comp (coherentTopology CompHaus) P
        (forget₂ (ModuleCat (ULift ℤ)) AddCommGrpCat)).symm)

end Paper
