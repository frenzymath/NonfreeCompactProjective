import Paper.CategoryTheory.BoundedSiteComparisonWitness
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Bounded representatives for the global condensed category

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 10.1--10.2
and §10.5, pp. 65--66 and 72--73. Before localization, an arrow from a
smaller representative to a larger one is a map into its restriction.
Chosen extension units from Proposition 10.16 form the morphism property
`globalCondensedTransitions`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

noncomputable section

/-- The bounded category of Definition 10.2 in the auxiliary coefficient
universe used by Definition 10.4 and the corrected Proposition 10.16.
Only the coefficient universe is lifted; the site and strict bound are
unchanged, and no cardinal bound on coefficient groups is imposed. -/
abbrev GlobalBoundedAbelianGroups (κ : Cardinal.{u})
    (hκ : IsUncountableStrongLimit κ) :=
  Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}

/-- The chosen left adjoint from Proposition 10.16, pp. 72--73.
All comparison data below come from the same existential witness. -/
def globalBoundedExtension {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') :
    GlobalBoundedAbelianGroups κ hκ ⥤ GlobalBoundedAbelianGroups κ' hκ' :=
  Classical.choose (boundedSiteComparisonWitness_exists hκ hκ' h)

/-- The right adjoint accompanying the chosen extension; Proposition 10.16. -/
def globalBoundedRestriction {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') :
    GlobalBoundedAbelianGroups κ' hκ' ⥤ GlobalBoundedAbelianGroups κ hκ :=
  Classical.choose
    (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hκ' h))

/-- The adjunction accompanying the chosen extension; Proposition 10.16. -/
def globalBoundedExtensionAdjunction {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') :
    globalBoundedExtension hκ hκ' h ⊣ globalBoundedRestriction hκ hκ' h :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hκ' h)))

/-- The complete underlying-presheaf identification of the right adjoint
with actual restriction; source: the corrected Proposition 10.16. -/
def globalBoundedRestrictionIso {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') :
    globalBoundedRestriction hκ hκ' h ⋙
        sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
      sheafToPresheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
          (boundedSiteInclusion h.le).op :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hκ' h))))

/-- Fullness of the chosen extension, from Proposition 10.16. -/
instance globalBoundedExtension_full {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') : (globalBoundedExtension hκ hκ' h).Full :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hκ' h))))).1

/-- Faithfulness of the chosen extension, from Proposition 10.16. -/
instance globalBoundedExtension_faithful {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') : (globalBoundedExtension hκ hκ' h).Faithful :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hκ' h))))).2.1

/-- The same extension preserves colimits, as asserted in Proposition 10.16. -/
instance globalBoundedExtension_preservesColimits {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') :
    CategoryTheory.Limits.PreservesColimits (globalBoundedExtension hκ hκ' h) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hκ' h))))).2.2.1

/-- The free-object identification for this same chosen extension.
Source: Proposition 10.16, p. 73. Both sides use Definition 10.4's
auxiliary coefficient universe and the original test-space bound. -/
def globalBoundedExtensionFreeIso {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') (X : TestSpaceCategory κ) :
    (globalBoundedExtension hκ hκ' h).obj (freeCondensedAbelian hκ X) ≅
      freeCondensedAbelian hκ' ((boundedSiteInclusion h.le).obj X) :=
  Classical.choice ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hκ' h))))).2.2.2.1 X)

/-- The unit as a natural transformation of underlying presheaves into
actual restriction, using the specified restriction isomorphism.
Source: Proposition 10.16 and its unit computation, pp. 72--73. -/
def globalBoundedExtensionUnit {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') :
    sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ⟶
      globalBoundedExtension hκ hκ' h ⋙
        sheafToPresheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat ⋙
          (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
            (boundedSiteInclusion h.le).op :=
  Functor.whiskerRight (globalBoundedExtensionAdjunction hκ hκ' h).unit
      (sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat) ≫
    Functor.whiskerLeft (globalBoundedExtension hκ hκ' h)
      (globalBoundedRestrictionIso hκ hκ' h).hom

/-- A sheaf represented at one bound; §10.5, p. 73. Zero sheaves are allowed. -/
structure BoundedCondensedRepresentative where
  bound : Cardinal.{u}
  hbound : IsUncountableStrongLimit bound
  obj : GlobalBoundedAbelianGroups bound hbound

namespace BoundedCondensedRepresentative

/-- A map into a larger bounded sheaf, evaluated only on the source site.
Source: the restriction adjunction in §10.5, pp. 72--73. -/
structure Hom (A B : BoundedCondensedRepresentative.{u}) where
  le : A.bound ≤ B.bound
  hom : A.obj.obj ⟶ (boundedSiteInclusion le).op ⋙ B.obj.obj

/-- Componentwise extensionality; maps are natural transformations as in
Definition 10.2, p. 66. Proof: after destructing both records, their
inequality proofs agree by proof irrelevance, and natural-transformation
extensionality identifies the remaining fields. -/
@[ext] theorem Hom.ext {A B : BoundedCondensedRepresentative.{u}}
    {f g : Hom A B} (h : ∀ U, f.hom.app U = g.hom.app U) : f = g := by
  cases f
  cases g
  congr 1
  exact NatTrans.ext (funext h)

/-- Identity of a bounded representative; Definition 10.2 and §10.5. -/
def id (A : BoundedCondensedRepresentative.{u}) : Hom A A where
  le := le_rfl
  hom :=
    { app := fun _ => 𝟙 _
      naturality := by
        intro U V k
        change A.obj.obj.map k ≫ 𝟙 _ = 𝟙 _ ≫ A.obj.obj.map k
        simp }

/-- Composition restricts the second transformation to the first source site.
Source: Definition 10.2 and the restriction construction of §10.5. -/
def comp {A B C : BoundedCondensedRepresentative.{u}} (f : Hom A B) (g : Hom B C) :
    Hom A C where
  le := f.le.trans g.le
  hom :=
    { app := fun U => f.hom.app U ≫ g.hom.app ((boundedSiteInclusion f.le).op.obj U)
      naturality := by
        intro U V k
        change A.obj.obj.map k ≫ (f.hom.app V ≫ g.hom.app _) =
          (f.hom.app U ≫ g.hom.app _) ≫ _
        rw [← Category.assoc, f.hom.naturality k, Category.assoc]
        exact congrArg (fun t => f.hom.app U ≫ t)
          (g.hom.naturality ((boundedSiteInclusion f.le).op.map k)) }

/-- The category of bounded representatives and restriction maps, §10.5.
All category laws follow componentwise from those of abelian groups. -/
instance : Category BoundedCondensedRepresentative.{u} where
  Hom := Hom
  id := id
  comp := comp
  id_comp f := by
    apply Hom.ext
    intro U
    change 𝟙 _ ≫ f.hom.app U = f.hom.app U
    exact Category.id_comp _
  comp_id f := by
    apply Hom.ext
    intro U
    exact Category.comp_id _
  assoc f g h := by
    apply Hom.ext
    intro U
    exact Category.assoc _ _ _

/-- Inclusion of a fixed bounded category into bounded representatives.
Source: Definition 10.2 and the assembly paragraph of §10.5, p. 73. -/
def inclusion (κ : Cardinal.{u}) (hκ : IsUncountableStrongLimit κ) :
    GlobalBoundedAbelianGroups κ hκ ⥤ BoundedCondensedRepresentative.{u} where
  obj F := ⟨κ, hκ, F⟩
  map f :=
    { le := le_rfl
      hom :=
        { app := fun U => f.hom.app U
          naturality := fun _ _ k => f.hom.naturality k } }
  map_id F := by apply Hom.ext; intro U; rfl
  map_comp f g := by apply Hom.ext; intro U; rfl

/-- The representative obtained by the left adjoint of Proposition 10.16. -/
def extend (A : BoundedCondensedRepresentative.{u}) {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (h : A.bound < κ) :
    BoundedCondensedRepresentative.{u} :=
  ⟨κ, hκ, (globalBoundedExtension A.hbound hκ h).obj A.obj⟩

/-- The adjunction unit, regarded as an arrow of bounded representatives.
Source: Proposition 10.16 and its unit computation, pp. 72--73. -/
def transition (A : BoundedCondensedRepresentative.{u}) {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (h : A.bound < κ) : A ⟶ A.extend hκ h where
  le := h.le
  hom := (globalBoundedExtensionUnit A.hbound hκ h).app A.obj

end BoundedCondensedRepresentative

/-- The arrows to be inverted are exactly the chosen extension units.
Source: Proposition 10.16 and the assembly paragraph of §10.5, p. 73.
The localization also inverts all composites of these arrows and transports
bounded isomorphisms automatically. -/
inductive GlobalCondensedTransition :
    ∀ {A B : BoundedCondensedRepresentative.{u}}, (A ⟶ B) → Prop where
  | unit (A : BoundedCondensedRepresentative.{u}) {κ : Cardinal.{u}}
      (hκ : IsUncountableStrongLimit κ) (h : A.bound < κ) :
      GlobalCondensedTransition (A.transition hκ h)

/-- The transition class as a Mathlib morphism property; §10.5, p. 73. -/
def globalCondensedTransitions : MorphismProperty BoundedCondensedRepresentative.{u} :=
  fun {_ _} f => GlobalCondensedTransition f

end
end Paper
