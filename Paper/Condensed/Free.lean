import Paper.Condensed.Coefficients

/-!
# Free objects on the full CompHaus site

The free/forgetful adjunction and the coherent-site Yoneda equivalence identify
maps from Mathlib's free abelian object with evaluation. Transporting this
equivalence through the coefficient equivalence gives the same description for
abelian-group-valued sheaves, naturally in both the space and the target sheaf.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section

namespace Paper

private abbrev E : CondensedAb.{u} ≌ Condensed.{u} AddCommGrpCat.{u+1} :=
  condensedAbGroupEquivalence

/-- Mathlib's free object, viewed as an abelian-group-valued coherent sheaf. -/
noncomputable def globalFreeGroup (Y : CompHaus.{u}) : Condensed.{u} AddCommGrpCat.{u+1} :=
  E.functor.obj (Condensed.freeAb.obj Y.toCondensed)

/-- Maps out of Mathlib's free abelian object are sections at the given CompHaus. -/
noncomputable def freeHomEval (Y : CompHaus.{u}) (P : CondensedAb.{u}) :
    (Condensed.freeAb.obj Y.toCondensed ⟶ P) ≃
      (Condensed.abForget.obj P).obj.obj (op Y) := by
  exact (Condensed.setAbAdjunction.homEquiv _ _).trans
    (coherentTopology CompHaus).uliftYonedaEquiv

/-- Free evaluation after the coefficient equivalence. -/
noncomputable def globalFreeHomEquiv (Y : CompHaus.{u})
    (G : Condensed.{u} AddCommGrpCat.{u+1}) :
    (globalFreeGroup Y ⟶ G) ≃ G.obj.obj (op Y) := by
  exact ((E.toAdjunction.homEquiv _ _).trans (freeHomEval Y (E.inverse.obj G))).trans
    (((forget AddCommGrpCat).mapIso
      (((sheafToPresheaf _ _).mapIso (E.counitIso.app G)).app (op Y))).toEquiv)

@[simp] theorem freeHomEval_naturality_right (Y : CompHaus.{u})
    {P Q : CondensedAb.{u}} (f : Condensed.freeAb.obj Y.toCondensed ⟶ P) (g : P ⟶ Q) :
    freeHomEval Y Q (f ≫ g) = g.hom.app (op Y) (freeHomEval Y P f) := by
  simp [freeHomEval, Adjunction.homEquiv_naturality_right]
  rfl

/-- The full-site free functor with abelian-group coefficients. -/
abbrev fullFreeFunctor : CompHaus.{u} ⥤ Condensed.{u} AddCommGrpCat.{u+1} :=
  compHausToCondensed ⋙ Condensed.freeAb ⋙ E.functor

@[simp] theorem globalFreeHomEquiv_naturality_right (Y : CompHaus.{u})
    {P Q : Condensed.{u} AddCommGrpCat.{u+1}}
    (f : globalFreeGroup Y ⟶ P) (g : P ⟶ Q) :
    globalFreeHomEquiv Y Q (f ≫ g) = g.hom.app (op Y) (globalFreeHomEquiv Y P f) := by
  change (E.counitIso.app Q).hom.hom.app (op Y)
      (freeHomEval Y (E.inverse.obj Q)
        ((E.toAdjunction.homEquiv _ _) (f ≫ g))) =
    g.hom.app (op Y) ((E.counitIso.app P).hom.hom.app (op Y)
      (freeHomEval Y (E.inverse.obj P) ((E.toAdjunction.homEquiv _ _) f)))
  rw [Adjunction.homEquiv_naturality_right, freeHomEval_naturality_right]
  exact ConcreteCategory.congr_hom
    (congr_app (congrArg (fun f ↦ f.hom) (E.counitIso.hom.naturality g)) (op Y)) _

@[simp] theorem freeHomEval_naturality_left {Y Z : CompHaus.{u}} (a : Y ⟶ Z)
    (P : CondensedAb.{u}) (f : Condensed.freeAb.obj Z.toCondensed ⟶ P) :
    freeHomEval Y P (Condensed.freeAb.map (compHausToCondensed.map a) ≫ f) =
      P.obj.map a.op (freeHomEval Z P f) := by
  simp only [freeHomEval, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left]
  exact (GrothendieckTopology.uliftYonedaEquiv_naturality _ _ _).symm

@[simp] theorem globalFreeHomEquiv_naturality_left {Y Z : CompHaus.{u}} (a : Y ⟶ Z)
    (P : Condensed.{u} AddCommGrpCat.{u+1}) (f : globalFreeGroup Z ⟶ P) :
    globalFreeHomEquiv Y P (fullFreeFunctor.map a ≫ f) =
      P.obj.map a.op (globalFreeHomEquiv Z P f) := by
  change (E.counitIso.app P).hom.hom.app (op Y)
      (freeHomEval Y (E.inverse.obj P)
        ((E.toAdjunction.homEquiv _ _)
          (E.functor.map (Condensed.freeAb.map (compHausToCondensed.map a)) ≫ f))) =
    P.obj.map a.op ((E.counitIso.app P).hom.hom.app (op Z)
      (freeHomEval Z (E.inverse.obj P) ((E.toAdjunction.homEquiv _ _) f)))
  rw [Adjunction.homEquiv_naturality_left]
  rw [freeHomEval_naturality_left]
  exact ConcreteCategory.congr_hom ((E.counitIso.hom.app P).hom.naturality a.op) _

end Paper
