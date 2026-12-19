import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Paper.CategoryTheory.GlobalCondensedTransitionUniversal
import Paper.CategoryTheory.LocalizationMultiplicativeClosure
import Paper.SetTheory.LargerStrongLimit

/-!
# Fractions for the global condensed category

Source: the assembly paragraph of Section 10.5, printed p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
Composites of the specified extension units admit a left calculus of fractions.
The two universal properties of the units compute the localized hom-sets at every fixed bound.
-/

universe u

open CategoryTheory Opposite

namespace Paper
noncomputable section
open BoundedCondensedRepresentative
set_option backward.isDefEq.respectTransparency false

/-- The specified extension units closed under identities and finite composition. -/
def globalCondensedTransitionComposites : MorphismProperty BoundedCondensedRepresentative.{u} :=
  globalCondensedTransitions.multiplicativeClosure

instance : globalCondensedTransitionComposites.{u}.IsMultiplicative :=
  inferInstanceAs globalCondensedTransitions.multiplicativeClosure.IsMultiplicative

/-- The forward universal property of extension units is preserved by composition. -/
lemma composites_precomp_bijective {A B : BoundedCondensedRepresentative.{u}}
    (w : A ⟶ B) (hw : globalCondensedTransitionComposites w)
    (C : BoundedCondensedRepresentative.{u}) (hC : B.bound ≤ C.bound) :
    Function.Bijective (fun f : B ⟶ C ↦ w ≫ f) := by
  induction hw with
  | of w hw =>
    cases hw with
    | unit hκ hA => exact transition_precomp_bijective _ C hκ hA hC
  | id A => simpa only [Category.id_comp] using
      (show Function.Bijective (fun f : A ⟶ C ↦ f) from Function.bijective_id)
  | @comp_of A B D f g hf hg ih =>
    have hg' : Function.Bijective (fun k : D ⟶ C ↦ g ≫ k) := by
      cases hg with
      | unit hκ hB => exact transition_precomp_bijective _ C hκ hB hC
    simpa only [Function.comp_def, Category.assoc] using
      (ih ((BoundedCondensedRepresentative.Hom.le g).trans hC)).comp hg'

/-- The backward universal property of extension units is preserved by composition. -/
lemma composites_postcomp_bijective {A B : BoundedCondensedRepresentative.{u}}
    (w : A ⟶ B) (hw : globalCondensedTransitionComposites w)
    (C : BoundedCondensedRepresentative.{u}) (hC : C.bound ≤ A.bound) :
    Function.Bijective (fun f : C ⟶ A ↦ f ≫ w) := by
  induction hw with
  | of w hw =>
    cases hw with
    | unit hκ hA => exact transition_postcomp_bijective _ C hκ hA hC
  | id A => simpa only [Category.comp_id] using
      (show Function.Bijective (fun f : C ⟶ A ↦ f) from Function.bijective_id)
  | @comp_of A B D f g hf hg ih =>
    have hg' : Function.Bijective (fun k : C ⟶ B ↦ k ≫ g) := by
      cases hg with
      | unit hκ hB =>
        exact transition_postcomp_bijective _ C hκ hB
          (hC.trans (BoundedCondensedRepresentative.Hom.le f))
    simpa only [Function.comp_def, Category.assoc] using hg'.comp (ih hC)

/-- To complete a right fraction, extend its target above both bounds and use
the forward universal property of its denominator. The same property cancels
any equality after precomposition, so the equalizing denominator can be an identity. -/
instance : globalCondensedTransitionComposites.{u}.HasLeftCalculusOfFractions where
  exists_leftFraction := by
    intro A B φ
    obtain ⟨κ, hκ, hκgt⟩ := exists_uncountableStrongLimit_gt (max A.bound B.bound)
    have hA : A.bound < κ := lt_of_le_of_lt (le_max_left _ _) hκgt
    have hB : B.bound < κ := lt_of_le_of_lt (le_max_right _ _) hκgt
    obtain ⟨g, hg⟩ := (composites_precomp_bijective φ.s φ.hs
      (B.extend hκ hB) hA.le).2 (φ.f ≫ B.transition hκ hB)
    exact ⟨⟨g, B.transition hκ hB,
      .of _ (.unit B hκ hB)⟩, hg.symm⟩
  ext := by
    intro A B C f g w hw hfg
    have heq := (composites_precomp_bijective w hw C
      (BoundedCondensedRepresentative.Hom.le f)).1 hfg
    exact ⟨C, 𝟙 C, .id C, by rw [heq]⟩

/-- The raw localization is faithful. Equality after localization is equality
after postcomposition by a denominator; its backward universal property cancels it. -/
lemma globalCondensedLocalization_faithful :
    (MorphismProperty.Q globalCondensedTransitions.{u}).Faithful := by
  let Q := MorphismProperty.Q globalCondensedTransitions.{u}
  have : Q.IsLocalization globalCondensedTransitionComposites :=
    localization_multiplicativeClosure globalCondensedTransitions
  constructor
  intro A B f g hfg
  obtain ⟨C, w, hw, h⟩ := (MorphismProperty.map_eq_iff_postcomp Q
    globalCondensedTransitionComposites f g).1 hfg
  exact (composites_postcomp_bijective w hw A (BoundedCondensedRepresentative.Hom.le f)).1 h

/-- Localization does not change hom-sets between representatives at the same bound.
A left fraction's numerator factors uniquely through its denominator by the backward
universal property. Faithfulness follows from cancellation of denominators. -/
lemma globalCondensedLocalization_map_bijective_sameBound
    (A B : BoundedCondensedRepresentative.{u}) (h : A.bound = B.bound) :
    Function.Bijective ((MorphismProperty.Q globalCondensedTransitions).map :
      (A ⟶ B) → _) := by
  let Q := MorphismProperty.Q globalCondensedTransitions.{u}
  have : Q.IsLocalization globalCondensedTransitionComposites :=
    localization_multiplicativeClosure globalCondensedTransitions
  have : Q.Faithful := globalCondensedLocalization_faithful
  refine ⟨Q.map_injective, ?_⟩
  intro f
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction Q globalCondensedTransitionComposites f
  obtain ⟨g, hg⟩ := (composites_postcomp_bijective φ.s φ.hs A h.le).2 φ.f
  refine ⟨g, ?_⟩
  rw [hφ]
  have : IsIso (Q.map φ.s) := Localization.inverts Q globalCondensedTransitionComposites _ φ.hs
  dsimp [MorphismProperty.LeftFraction.map]
  rw [← hg, Q.map_comp]
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rfl

end
end Paper
