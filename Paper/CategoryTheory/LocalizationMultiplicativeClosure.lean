import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Localization is unchanged by multiplicative closure

This is a general consequence of the strict universal property of localization.
Mathlib supplies the multiplicative closure and the strict universal property;
the comparison below lets its calculus of fractions be applied after closing
the original class under identities and composition.
-/

open CategoryTheory
universe u v u' v'
namespace Paper
noncomputable section

/-- Inverting a class also inverts its multiplicative closure: the inverse image
of isomorphisms is multiplicative. -/
lemma inverts_multiplicativeClosure {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (W : MorphismProperty C) (F : C ⥤ D)
    (hF : W.IsInvertedBy F) : W.multiplicativeClosure.IsInvertedBy F := by
  rw [MorphismProperty.IsInvertedBy.iff_le_inverseImage_isomorphisms]
  exact (W.multiplicativeClosure_le_iff _).2 hF

/-- The original explicit localization satisfies the strict universal property
for the multiplicative closure, since the classes have the same inverting functors. -/
def closureUniversalProperty {C : Type u} [Category.{v} C]
    (W : MorphismProperty C) (E : Type u') [Category.{v'} E] :
    Localization.StrictUniversalPropertyFixedTarget W.Q W.multiplicativeClosure E where
  inverts := inverts_multiplicativeClosure W W.Q W.Q_inverts
  lift F hF := Localization.Construction.lift F
    (fun _ _ f hf ↦ hF f (W.le_multiplicativeClosure f hf))
  fac _F _hF := Localization.Construction.fac _ _
  uniq := Localization.Construction.uniq

/-- Adjoining identities and composites to the inverted class does not change
its localization. This uses the strict universal property in both target categories. -/
lemma localization_multiplicativeClosure {C : Type u} [Category.{v} C]
    (W : MorphismProperty C) : W.Q.IsLocalization W.multiplicativeClosure :=
  Functor.IsLocalization.mk' _ _ (closureUniversalProperty W _)
    (closureUniversalProperty W _)
end
end Paper
