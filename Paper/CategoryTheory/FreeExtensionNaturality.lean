import Paper.CategoryTheory.FreePreservation
import Paper.CategoryTheory.FreeMapBracket

/-!
# Naturality of the bounded free-object extension comparison

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.4 and
Proposition 10.16, printed pp. 67 and 73. The comparison is normalized by
the identity generator, so it respects the maps induced by continuous maps.
-/

universe u

open CategoryTheory Opposite

namespace Paper

noncomputable section

variable {κ μ : Cardinal.{u}}
  (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ) (h : κ < μ)
  (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
    Sheaf (generatedTopology μ hμ.1.le) AddCommGrpCat.{u+1})
  (R : Sheaf (generatedTopology μ hμ.1.le) AddCommGrpCat.{u+1} ⥤
    Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
  (adj : L ⊣ R)
  (hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
    sheafToPresheaf (generatedTopology μ hμ.1.le) AddCommGrpCat ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (boundedSiteInclusion h.le).op)

/-- The identity-generator-normalized comparison respects all free maps.

Source: Definition 10.4 and Proposition 10.16, pp. 67 and 73.
Proof: apply the adjunction Hom equivalence and then the smaller free
object's evaluation equivalence. The left side restricts the larger
identity generator along the given map; the right side applies the larger
free map to the identity generator. Naturality of the restriction
identification and the bracket formula make both equal to the same bracket.
Both equivalences are injective, so the original morphisms are equal.
-/
theorem freeCondensedExtensionComparison_naturality
    {X Y : TestSpaceCategory κ} (f : X ⟶ Y) :
    L.map (freeCondensedMap hκ f) ≫ freeCondensedExtensionComparison hκ hμ h L R adj hR Y =
      freeCondensedExtensionComparison hκ hμ h L R adj hR X ≫
        freeCondensedMap hμ ((boundedSiteInclusion h.le).map f) := by
  let j := boundedSiteInclusion h.le
  let ZX := freeCondensedAbelian hμ (j.obj X)
  let ZY := freeCondensedAbelian hμ (j.obj Y)
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  apply (freeCondensedHomEquiv hκ X (R.obj ZY)).injective
  rw [freeCondensedHomEquiv_naturality_left, freeCondensedHomEquiv_naturality_right]
  dsimp only [ZY, j]
  simp only [freeCondensedExtensionComparison, Equiv.apply_symm_apply]
  have hleft := ConcreteCategory.congr_hom
    ((hR.inv.app ZY).naturality f.op)
    (freeCondensedBracket hμ (j.obj Y) (j.obj Y) (𝟙 _))
  have hright := ConcreteCategory.congr_hom
    (congrArg (fun η ↦ η.app (op X))
      (hR.inv.naturality (freeCondensedMap hμ (j.map f))))
    (freeCondensedBracket hμ (j.obj X) (j.obj X) (𝟙 _))
  have hbracket := freeCondensedEvaluation_app hμ (j.obj Y) ZY (𝟙 ZY) (j.obj X) (j.map f)
  change freeCondensedBracket hμ (j.obj Y) (j.obj X) (j.map f) =
    ZY.obj.map (j.map f).op (freeCondensedBracket hμ (j.obj Y) (j.obj Y) (𝟙 _)) at hbracket
  change (R.obj ZY).obj.map f.op
      (((hR.inv.app ZY).app (op Y)) (freeCondensedBracket hμ (j.obj Y) (j.obj Y) (𝟙 _))) =
    ((R.map (freeCondensedMap hμ (j.map f))).hom.app (op X))
      (((hR.inv.app ZX).app (op X)) (freeCondensedBracket hμ (j.obj X) (j.obj X) (𝟙 _)))
  change ((hR.inv.app ZY).app (op X))
      (ZY.obj.map (j.map f).op (freeCondensedBracket hμ (j.obj Y) (j.obj Y) (𝟙 _))) =
    (R.obj ZY).obj.map f.op
      (((hR.inv.app ZY).app (op Y)) (freeCondensedBracket hμ (j.obj Y) (j.obj Y) (𝟙 _))) at hleft
  change ((hR.inv.app ZY).app (op X))
      ((freeCondensedMap hμ (j.map f)).hom.app (op (j.obj X))
        (freeCondensedBracket hμ (j.obj X) (j.obj X) (𝟙 _))) =
    ((R.map (freeCondensedMap hμ (j.map f))).hom.app (op X))
      (((hR.inv.app ZX).app (op X)) (freeCondensedBracket hμ (j.obj X) (j.obj X) (𝟙 _))) at hright
  rw [freeCondensedMap_bracket, Category.id_comp] at hright
  exact hleft.symm.trans ((congrArg ((hR.inv.app ZY).app (op X)) hbracket.symm).trans hright)

/-- The canonical free-object comparison is a natural isomorphism in the
space of generators; source: Proposition 10.16, printed p. 73.
Its component data are the existing canonical isomorphisms, and naturality
is the preceding generator calculation. -/
def freeCondensedExtensionNatIso :
    freeCondensedFunctor hκ ⋙ L ≅ boundedSiteInclusion h.le ⋙ freeCondensedFunctor hμ :=
  NatIso.ofComponents (freeCondensedExtensionIso hκ hμ h L R adj hR)
    (fun f ↦ freeCondensedExtensionComparison_naturality hκ hμ h L R adj hR f)

end
end Paper
