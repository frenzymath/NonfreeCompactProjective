import Paper.CategoryTheory.BoundedLeftKan

/-!
# Adjunction for the bounded-site extension

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.16,
proof of the first paragraph, printed p. 72.
-/

universe u

open CategoryTheory

namespace Paper

/-- The sheafified left Kan extension has the canonical unit as the unit of an
adjunction with restriction.

Source: Proposition 10.16, first paragraph of the proof, p. 72.  The ordinary
left Kan adjunction identifies maps from the presheaf extension with maps from
the original presheaf after restriction.  Composing it with the larger-site
sheafification adjunction, and restricting along the fully faithful inclusion
of sheaves into presheaves, gives an adjunction between the displayed bounded
sheaf categories.  Its unit is the Kan unit followed by the restriction of the
sheafification unit, which is `boundedSiteExtensionUnit`.

The construction uses the pointwise Kan-extension instance and the
site-pair theorem that restriction sends larger sheaves to smaller sheaves.
The proof is deferred to stage 3; the existential proposition keeps the
data-producing definition below non-hollow.
-/
theorem boundedSiteExtensionAdjunction_exists
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ') :
    ∃ adj : boundedSiteExtension hκ hκ' hκκ' ⊣ boundedSiteRestriction hκ hκ' hκκ',
      ∀ F, adj.unit.app F = boundedSiteExtensionUnit hκ hκ' hκκ' F := by
  let adj : boundedSiteExtension hκ hκ' hκκ' ⊣ boundedSiteRestriction hκ hκ' hκκ' :=
    Adjunction.restrictFullyFaithful
      (((boundedSiteInclusion hκκ'.le).op.lanAdjunction AddCommGrpCat.{u}).comp
        (sheafificationAdjunction (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u}))
      (fullyFaithfulSheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u})
      (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
  refine ⟨adj, fun F ↦ ?_⟩
  apply (sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u}).map_injective
  dsimp only [adj]
  rfl

/-- A chosen adjunction exhibiting the bounded-site extension as left adjoint
to restriction.

Source: Proposition 10.16, first paragraph of the proof, p. 72. -/
noncomputable def boundedSiteExtensionAdjunction
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ') :
    boundedSiteExtension hκ hκ' hκκ' ⊣ boundedSiteRestriction hκ hκ' hκκ' :=
  Classical.choose (boundedSiteExtensionAdjunction_exists hκ hκ' hκκ')

/-- The unit of the chosen bounded-site adjunction is the canonical extension
unit defined from the Kan and sheafification units.

Source: Proposition 10.16, first paragraph of the proof, p. 72.  This follows
by choosing the witness in `boundedSiteExtensionAdjunction_exists`. -/
theorem boundedSiteExtensionAdjunction_unit_app
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ')
    (F : CondensedAbelianGroups κ hκ) :
    (boundedSiteExtensionAdjunction hκ hκ' hκκ').unit.app F =
      boundedSiteExtensionUnit hκ hκ' hκκ' F :=
  (Classical.choose_spec (boundedSiteExtensionAdjunction_exists hκ hκ' hκκ')) F

end Paper
