import Paper.CategoryTheory.GlobalCondensed

/-!
# Full faithfulness of bounded inclusions

Source: the common-bound description of morphisms in §10.5, p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory

namespace Paper

set_option backward.isDefEq.respectTransparency false in
/-- The map on each bounded hom-set is bijective. Source: §10.5, p. 73.
Proof: enlarge once, use full faithfulness of extension and the common-bound
bijection, and identify the composite with the original map by naturality
of the specified extension isomorphism. -/
theorem globalCondensedInclusion_map_bijective (κ : Cardinal.{u})
    (hκ : IsUncountableStrongLimit κ) (P Q : GlobalBoundedAbelianGroups κ hκ) :
    Function.Bijective ((globalCondensedInclusion κ hκ).map :
      (P ⟶ Q) → ((globalCondensedInclusion κ hκ).obj P ⟶
        (globalCondensedInclusion κ hκ).obj Q)) := by
  obtain ⟨μ, hμ, h⟩ := exists_uncountableStrongLimit_gt κ
  let L := globalBoundedExtension hκ hμ h
  let e := globalCondensedExtensionIso hκ hμ h
  have hcomp := (globalCondensedCommonBoundMap_bijective
    ⟨κ, hκ, P⟩ ⟨κ, hκ, Q⟩ hμ h h).comp
      (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.bijective
  have heq : (globalCondensedCommonBoundMap ⟨κ, hκ, P⟩ ⟨κ, hκ, Q⟩ hμ h h) ∘
      L.map = (globalCondensedInclusion κ hκ).map (X := P) (Y := Q) := by
    funext f
    change (e.app P).hom ≫ (L ⋙ globalCondensedInclusion μ hμ).map f ≫
      (e.app Q).inv = (globalCondensedInclusion κ hκ).map f
    simpa only [← Iso.app_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun t ↦ t ≫ (e.app Q).inv) (e.hom.naturality f).symm
  change Function.Bijective (globalCondensedCommonBoundMap
    ⟨κ, hκ, P⟩ ⟨κ, hκ, Q⟩ hμ h h ∘ L.map) at hcomp
  rwa [heq] at hcomp

/-- Bounded inclusions are full, by the common-bound hom bijection (§10.5, p. 73). -/
instance globalCondensedInclusion_full (κ : Cardinal.{u})
    (hκ : IsUncountableStrongLimit κ) : (globalCondensedInclusion κ hκ).Full where
  map_surjective := (globalCondensedInclusion_map_bijective κ hκ _ _).surjective

/-- Bounded inclusions are faithful, by the common-bound hom bijection (§10.5, p. 73). -/
instance globalCondensedInclusion_faithful (κ : Cardinal.{u})
    (hκ : IsUncountableStrongLimit κ) : (globalCondensedInclusion κ hκ).Faithful where
  map_injective h := (globalCondensedInclusion_map_bijective κ hκ _ _).injective h

end Paper
