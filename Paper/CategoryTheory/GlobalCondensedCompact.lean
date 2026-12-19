import Paper.CategoryTheory.GlobalCondensedFullyFaithful
import Paper.CategoryTheory.CompactnessCommonImage
import Paper.SetTheory.FamilyStrongLimit

/-!
# Stable compactness in the global condensed category

Source: the compactness comparison in §10.5, p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u
open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false in
/-- Stable bounded compactness implies global compactness for `u`-small diagrams.
Source: §10.5, p. 73. Proof: for any given global filtered colimit, choose a
strong-limit bound above its vertex, all diagram object bounds, and the
initial bound. Its whole cocone lies in the essential image of that bounded
inclusion. Full faithfulness and bounded compactness then give the colimit
of global hom-sets, after transporting the source along its transition
isomorphism. The indexing universe is exactly the one used by the family
strong-limit theorem; no bound for a larger family is assumed. -/
theorem globalCondensed_stable_compact {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (P : GlobalBoundedAbelianGroups κ hκ)
    (hP : ∀ (μ : Cardinal.{u}) (hμ : IsUncountableStrongLimit μ) (h : κ < μ),
      IsFinitelyPresentable.{u} ((globalBoundedExtension hκ hμ h).obj P)) :
    IsFinitelyPresentable.{u} ((globalCondensedInclusion κ hκ).obj P) := by
  classical
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  let reps := (Localization.Construction.objEquiv globalCondensedTransitions).symm
  obtain ⟨μ, hμ, hκμ, hK⟩ := exists_uncountableStrongLimit_gt_family
    (max κ (reps c.pt).bound) (fun j : J ↦ (reps (K.obj j)).bound)
  have hκ' : κ < μ := (le_max_left _ _).trans_lt hκμ
  have hpt : (reps c.pt).bound < μ := (le_max_right _ _).trans_lt hκμ
  let I := globalCondensedInclusion μ hμ
  let Pμ := (globalBoundedExtension hκ hμ hκ').obj P
  let iP : (globalCondensedInclusion κ hκ).obj P ≅ I.obj Pμ :=
    (globalCondensedExtensionIso hκ hμ hκ').app P
  have : IsFinitelyPresentable.{u} Pμ := hP μ hμ hκ'
  have hK' : ∀ j, I.essImage (K.obj j) := by
    intro j
    exact ⟨(globalBoundedExtension (reps (K.obj j)).hbound hμ (hK j)).obj
      (reps (K.obj j)).obj, ⟨(globalCondensedTransitionIso (reps (K.obj j)) hμ (hK j)).symm⟩⟩
  have hpt' : I.essImage c.pt :=
    ⟨(globalBoundedExtension (reps c.pt).hbound hμ hpt).obj (reps c.pt).obj,
      ⟨(globalCondensedTransitionIso (reps c.pt) hμ hpt).symm⟩⟩
  obtain ⟨hH⟩ := isColimit_coyoneda_of_essImage I Pμ hc hK' hpt'
  exact ⟨IsColimit.mapCoconeEquiv (coyoneda.mapIso iP.op) hH⟩

end Paper
