import Paper.Condensed.BoundedSite
import Paper.Condensed.Free
import Paper.CategoryTheory.FreeEvaluation
import Paper.CategoryTheory.FreeExtensionNaturality

/-!
# The bounded-to-CompHaus comparison preserves free objects

For the same restriction adjunction as in `BoundedSite`, both the extended
bounded free object and the full free object represent evaluation at the space.
Their canonical comparison is an isomorphism by Yoneda, and these isomorphisms
are natural in the bounded space. This is the free-object part of Proposition
10.16, pp. 72–73, with the larger site equal to all of CompHaus.
-/

universe u
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Paper

noncomputable section
variable {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
  (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
    Condensed.{u} AddCommGrpCat.{u+1})
  (R : Condensed.{u} AddCommGrpCat.{u+1} ⥤
    Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
  (adj : L ⊣ R)
  (hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
    sheafToPresheaf (coherentTopology CompHaus) AddCommGrpCat ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (boundedCompHaus κ).op)

/-- The restriction adjunction identifies maps from the extended bounded free
object with sections on the original bounded space. -/
def extensionHomEval (X : TestSpaceCategory κ)
    (G : Condensed.{u} AddCommGrpCat.{u+1}) :
    (L.obj (freeCondensedAbelian hκ X) ⟶ G) ≃ G.obj.obj (op X.obj) :=
  ((adj.homEquiv _ _).trans (freeCondensedHomEquiv hκ X (R.obj G))).trans
    (((forget AddCommGrpCat).mapIso ((hR.app G).app (op X))).toEquiv)

theorem extensionHomEval_right (X : TestSpaceCategory κ)
    {G H : Condensed.{u} AddCommGrpCat.{u+1}}
    (f : L.obj (freeCondensedAbelian hκ X) ⟶ G) (g : G ⟶ H) :
    extensionHomEval hκ L R adj hR X H (f ≫ g) =
      g.hom.app (op X.obj) (extensionHomEval hκ L R adj hR X G f) := by
  change (hR.hom.app H).app (op X)
      (freeCondensedHomEquiv hκ X (R.obj H) ((adj.homEquiv _ _) (f ≫ g))) =
    g.hom.app (op X.obj) ((hR.hom.app G).app (op X)
      (freeCondensedHomEquiv hκ X (R.obj G) ((adj.homEquiv _ _) f)))
  rw [adj.homEquiv_naturality_right, freeCondensedHomEquiv_naturality_right]
  exact ConcreteCategory.congr_hom (congr_app (hR.hom.naturality g) (op X)) _

theorem extensionHomEval_left {X Y : TestSpaceCategory κ} (a : X ⟶ Y)
    (G : Condensed.{u} AddCommGrpCat.{u+1})
    (f : L.obj (freeCondensedAbelian hκ Y) ⟶ G) :
    extensionHomEval hκ L R adj hR X G (L.map (freeCondensedMap hκ a) ≫ f) =
      G.obj.map a.hom.op (extensionHomEval hκ L R adj hR Y G f) := by
  change (hR.hom.app G).app (op X)
      (freeCondensedHomEquiv hκ X (R.obj G) ((adj.homEquiv _ _)
        (L.map (freeCondensedMap hκ a) ≫ f))) =
    G.obj.map a.hom.op ((hR.hom.app G).app (op Y)
      (freeCondensedHomEquiv hκ Y (R.obj G) ((adj.homEquiv _ _) f)))
  rw [adj.homEquiv_naturality_left, freeCondensedHomEquiv_naturality_left]
  exact ConcreteCategory.congr_hom ((hR.hom.app G).naturality a.op) _

/-- The comparison determined by the identity generator of the full free object. -/
def fullFreeComparison (X : TestSpaceCategory κ) :
    L.obj (freeCondensedAbelian hκ X) ⟶ globalFreeGroup X.obj :=
  (extensionHomEval hκ L R adj hR X _).symm
    (globalFreeHomEquiv X.obj _ (𝟙 _))

theorem fullFreeComparison_eval (X : TestSpaceCategory κ)
    (G : Condensed.{u} AddCommGrpCat.{u+1}) (g : globalFreeGroup X.obj ⟶ G) :
    extensionHomEval hκ L R adj hR X G (fullFreeComparison hκ L R adj hR X ≫ g) =
      globalFreeHomEquiv X.obj G g := by
  rw [extensionHomEval_right]
  simp only [fullFreeComparison, Equiv.apply_symm_apply]
  simpa using (globalFreeHomEquiv_naturality_right X.obj (𝟙 _) g).symm

instance fullFreeComparison_isIso (X : TestSpaceCategory κ) :
    IsIso (fullFreeComparison hκ L R adj hR X) := by
  apply isIso_of_coyoneda_map_bijective
  intro G
  apply ((extensionHomEval hκ L R adj hR X G).bijective.of_comp_iff' _).mp
  change Function.Bijective (fun g ↦
    extensionHomEval hκ L R adj hR X G (fullFreeComparison hκ L R adj hR X ≫ g))
  simpa only [fullFreeComparison_eval] using (globalFreeHomEquiv X.obj G).bijective

/-- The canonical comparison is an isomorphism by its evaluation property. -/
def fullFreeComparisonIso (X : TestSpaceCategory κ) :
    L.obj (freeCondensedAbelian hκ X) ≅ globalFreeGroup X.obj :=
  asIso (fullFreeComparison hκ L R adj hR X)

/-- The comparisons form a natural isomorphism of free functors. -/
def fullFreeComparisonNatIso :
    freeCondensedFunctor hκ ⋙ L ≅ boundedCompHaus κ ⋙ fullFreeFunctor :=
  NatIso.ofComponents (fullFreeComparisonIso hκ L R adj hR) (by
    intro X Y a
    apply (extensionHomEval hκ L R adj hR X _).injective
    change extensionHomEval hκ L R adj hR X _
      (L.map (freeCondensedMap hκ a) ≫ fullFreeComparison hκ L R adj hR Y) =
      extensionHomEval hκ L R adj hR X _
        (fullFreeComparison hκ L R adj hR X ≫ fullFreeFunctor.map a.hom)
    rw [extensionHomEval_left, fullFreeComparison_eval]
    simp only [fullFreeComparison, Equiv.apply_symm_apply]
    have h := globalFreeHomEquiv_naturality_left a.hom (globalFreeGroup Y.obj) (𝟙 _)
    dsimp only [fullFreeFunctor, Functor.comp_map, Functor.comp_obj, globalFreeGroup] at *
    simpa only [Category.comp_id] using h.symm)
end
end Paper
