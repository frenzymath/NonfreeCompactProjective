import Paper.CategoryTheory.GlobalCondensedFullyFaithful
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Stable projectivity in the global condensed category

Source: the projectivity comparison in §10.5, p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u
open CategoryTheory CategoryTheory.Limits

namespace Paper

set_option backward.isDefEq.respectTransparency false in
/-- Stable bounded projectivity implies global projectivity.
Source: §10.5, p. 73. Proof: place the source and target of an epimorphism
and the given bounded object at one larger bound. Fullness lifts the arrows;
faithfulness reflects the epimorphism, and bounded projectivity supplies the
lift. Conjugating its image by transition isomorphisms gives the global lift. -/
theorem globalCondensed_stable_projective {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (P : GlobalBoundedAbelianGroups κ hκ)
    (hP : ∀ (μ : Cardinal.{u}) (hμ : IsUncountableStrongLimit μ) (h : κ < μ),
      Projective ((globalBoundedExtension hκ hμ h).obj P)) :
    Projective ((globalCondensedInclusion κ hκ).obj P) := by
  classical
  refine ⟨fun {E X} f e he ↦ ?_⟩
  let A := (Localization.Construction.objEquiv globalCondensedTransitions).symm E
  let B := (Localization.Construction.objEquiv globalCondensedTransitions).symm X
  obtain ⟨μ, hμ, h⟩ := exists_uncountableStrongLimit_gt (max κ (max A.bound B.bound))
  have hκμ : κ < μ := (le_max_left _ _).trans_lt h
  have hA : A.bound < μ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h
  have hB : B.bound < μ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h
  let I := globalCondensedInclusion μ hμ
  let Pμ := (globalBoundedExtension hκ hμ hκμ).obj P
  let Aμ := (globalBoundedExtension A.hbound hμ hA).obj A.obj
  let Bμ := (globalBoundedExtension B.hbound hμ hB).obj B.obj
  let iP : (globalCondensedInclusion κ hκ).obj P ≅ I.obj Pμ :=
    (globalCondensedExtensionIso hκ hμ hκμ).app P
  let iA : E ≅ I.obj Aμ := globalCondensedTransitionIso A hμ hA
  let iB : X ≅ I.obj Bμ := globalCondensedTransitionIso B hμ hB
  let eμ : Aμ ⟶ Bμ := I.preimage (iA.inv ≫ e ≫ iB.hom)
  let fμ : Pμ ⟶ Bμ := I.preimage (iP.inv ≫ f ≫ iB.hom)
  have : Epi (I.map eμ) := by
    dsimp [eμ]
    rw [I.map_preimage]
    infer_instance
  have : Epi eμ := I.epi_of_epi_map inferInstance
  have : Projective Pμ := hP μ hμ hκμ
  obtain ⟨g, hg⟩ := Projective.factors fμ eμ
  refine ⟨iP.hom ≫ I.map g ≫ iA.inv, ?_⟩
  have hm := congrArg I.map hg
  dsimp [fμ, eμ] at hm
  simp only [Functor.map_comp, Functor.map_preimage] at hm
  calc
    (iP.hom ≫ I.map g ≫ iA.inv) ≫ e =
      iP.hom ≫ (I.map g ≫ (iA.inv ≫ e ≫ iB.hom)) ≫ iB.inv := by simp
    _ = iP.hom ≫ (iP.inv ≫ f ≫ iB.hom) ≫ iB.inv := by rw [hm]
    _ = f := by simp

end Paper
