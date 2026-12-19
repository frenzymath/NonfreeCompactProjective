import Paper.CategoryTheory.FreeBoundedRepresentative

/-! # Raw maps from a free object are determined by the identity bracket

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Equality of raw maps from a free object can be tested on its identity
bracket. Source: the universal property after Definition 10.4, p. 67.
Proof: transport each transformation through the inverse restriction
identification to a sheaf morphism. Injectivity of free evaluation makes
these morphisms equal, and the restriction isomorphism cancels. -/
theorem freeRawHom_ext {κ μ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (h : κ < μ) (X : TestSpaceCategory κ) (B : GlobalBoundedAbelianGroups μ hμ)
    (f g : freeBoundedRepresentative hκ X ⟶ ⟨μ, hμ, B⟩)
    (he : f.hom.app (op X) (freeCondensedBracket hκ X X (𝟙 X)) =
      g.hom.app (op X) (freeCondensedBracket hκ X X (𝟙 X))) : f = g := by
  let r := globalBoundedRestrictionIso hκ hμ h
  let f' : freeCondensedAbelian hκ X ⟶ (globalBoundedRestriction hκ hμ h).obj B :=
    ⟨f.hom ≫ r.inv.app B⟩
  let g' : freeCondensedAbelian hκ X ⟶ (globalBoundedRestriction hκ hμ h).obj B :=
    ⟨g.hom ≫ r.inv.app B⟩
  have e : f' = g' := (freeCondensedHomEquiv hκ X _).injective
    (congrArg ((r.inv.app B).app (op X)) he)
  apply BoundedCondensedRepresentative.Hom.ext
  intro U
  have e' := congrArg (fun t => t.hom.app U) e
  change f.hom.app U ≫ (r.inv.app B).app U =
    g.hom.app U ≫ (r.inv.app B).app U at e'
  exact (cancel_mono (((r.app B).app U).inv)).mp e'

end

end Paper
