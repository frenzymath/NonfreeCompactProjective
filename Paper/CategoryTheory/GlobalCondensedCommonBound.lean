import Paper.CategoryTheory.GlobalCondensedFractions

/-!
# Common-bound morphisms in the global condensed category

Source: `literature/nonfree_tree_algebra_lecture.pdf`, §10.5, p. 73.
The localization has explicit path-quotient morphisms; the common-bound
comparison below identifies each hom-set with a bounded hom-set.
-/

universe u

open CategoryTheory Opposite

namespace Paper

noncomputable section

/-- The global object represented by `A`; §10.5, p. 73. -/
def BoundedCondensedRepresentative.toGlobal (A : BoundedCondensedRepresentative.{u}) :
    MorphismProperty.Localization globalCondensedTransitions.{u} :=
  (MorphismProperty.Q globalCondensedTransitions).obj A

/-- The canonical functor from a bounded category to the global one;
source: §10.5, p. 73. -/
def globalCondensedInclusion (κ : Cardinal.{u}) (hκ : IsUncountableStrongLimit κ) :
    GlobalBoundedAbelianGroups κ hκ ⥤ (MorphismProperty.Localization globalCondensedTransitions.{u}) :=
  BoundedCondensedRepresentative.inclusion κ hκ ⋙
    MorphismProperty.Q globalCondensedTransitions

/-- The specified identification with any larger-bound representative.
Source: Proposition 10.16 and the assembly paragraph of §10.5, p. 73. -/
def globalCondensedTransitionIso (A : BoundedCondensedRepresentative.{u})
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) (h : A.bound < κ) :
    A.toGlobal ≅ (A.extend hκ h).toGlobal :=
  Localization.Construction.wIso (W := globalCondensedTransitions) (A.transition hκ h) (GlobalCondensedTransition.unit A hκ h)

set_option backward.isDefEq.respectTransparency false in
/-- The bounded inclusion commutes with enlargement by a specified natural
isomorphism; source: Proposition 10.16 and §10.5, p. 73. Naturality is
exactly the naturality of the adjunction unit before localization. -/
def globalCondensedExtensionIso {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
    (h : κ < κ') :
    globalCondensedInclusion κ hκ ≅
      globalBoundedExtension hκ hκ' h ⋙ globalCondensedInclusion κ' hκ' :=
  NatIso.ofComponents
    (fun F => globalCondensedTransitionIso ⟨κ, hκ, F⟩ hκ' h)
    (by
      intro F G f
      let Q := MorphismProperty.Q globalCondensedTransitions.{u}
      change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
      rw [← Q.map_comp, ← Q.map_comp]
      apply congrArg Q.map
      apply BoundedCondensedRepresentative.Hom.ext
      intro U
      exact congrArg (fun t => t.app U)
        ((globalBoundedExtensionUnit hκ hκ' h).naturality f))

/-- Any specified isomorphism at a common bound gives a global isomorphism.
Source: the assembly paragraph of §10.5, p. 73. The bounded isomorphism is
transported between the two specified transition isomorphisms. -/
def globalCondensedCommonBoundIso (A B : BoundedCondensedRepresentative.{u})
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hA : A.bound < κ) (hB : B.bound < κ)
    (e : (globalBoundedExtension A.hbound hκ hA).obj A.obj ≅
      (globalBoundedExtension B.hbound hκ hB).obj B.obj) :
    A.toGlobal ≅ B.toGlobal :=
  globalCondensedTransitionIso A hκ hA ≪≫
    (globalCondensedInclusion κ hκ).mapIso e ≪≫
      (globalCondensedTransitionIso B hκ hB).symm

/-- A bounded arrow at a common strictly larger bound, viewed globally.
Source: the common-bound description in §10.5, p. 73. -/
def globalCondensedCommonBoundMap (A B : BoundedCondensedRepresentative.{u})
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hA : A.bound < κ) (hB : B.bound < κ)
    (f : (globalBoundedExtension A.hbound hκ hA).obj A.obj ⟶
      (globalBoundedExtension B.hbound hκ hB).obj B.obj) :
    A.toGlobal ⟶ B.toGlobal :=
  (globalCondensedTransitionIso A hκ hA).hom ≫
    (globalCondensedInclusion κ hκ).map f ≫
      (globalCondensedTransitionIso B hκ hB).inv


/-- Every global arrow is represented uniquely at any common strictly larger
strong-limit bound.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, §10.5, p. 73,
paragraph beginning “The bounded categories can now be combined”.

Proof: For each bounded arrow `f : A → B`, the restriction adjunction uniquely
factors it as the unit `A → L(A)` at `B.bound`, followed by the bounded
transpose of `f` (when the two bounds agree, use `f` itself). Restriction
composes by identity on the underlying test spaces. Thus the two left
adjoints along consecutive inclusions and the direct left adjoint have the
canonical comparison isomorphism characterized by compatibility of their
units. Uniqueness under adjunction makes these comparisons coherent for
three inclusions and for identity inclusions.

A global arrow is a finite path of bounded arrows and formal inverses of
extension units. Choose a strong-limit bound `ν` strictly above the given
common bound `κ` and every vertex bound of the path, using
`exists_uncountableStrongLimit_gt` on their finite maximum. Transport its
vertices and arrows to `ν` using the preceding adjunction transposes and
comparison isomorphisms. Unit arrows become the specified comparison
isomorphisms, so the formal inverses become their inverses. Consequently the
path gives a bounded arrow from the enlarged image of `A` to that of `B`.
The comparisons identify these objects with the extensions of their images
at `κ`. Fullness of the transition from `κ` to `ν` lifts this arrow uniquely
to `κ`. The unit and bounded-composition relations in the localization show
that the original path equals the displayed common-bound map of that lift.
This proves surjectivity.

For injectivity, equality in the localization is a finite chain generated
by bounded identity/composition relations, unit-inverse relations, and
composition with other paths. Choose `ν` above all bounds in this finite
chain and above `κ`. The same coherent transport takes each generating
relation to a valid equality in the bounded category at `ν`: identities and
composition by functoriality, and inverse relations by the comparison
isomorphisms. Hence the two original arrows at `κ` have equal images at
`ν`. Faithfulness of the transition from `κ` to `ν` makes them equal at
`κ`, as required. Empty paths and zero bounded arrows are included in this
argument; no nonzero or nonempty-space hypothesis is used.
-/
theorem globalCondensedCommonBoundMap_bijective
    (A B : BoundedCondensedRepresentative.{u}) {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hA : A.bound < κ) (hB : B.bound < κ) :
    Function.Bijective (globalCondensedCommonBoundMap A B hκ hA hB) := by
  have hI := (BoundedCondensedRepresentative.inclusionFullyFaithful κ hκ).map_bijective
    ((globalBoundedExtension A.hbound hκ hA).obj A.obj)
    ((globalBoundedExtension B.hbound hκ hB).obj B.obj)
  have hQ := globalCondensedLocalization_map_bijective_sameBound
    (A.extend hκ hA) (B.extend hκ hB) rfl
  let e := Iso.homCongr (globalCondensedTransitionIso A hκ hA).symm
    (globalCondensedTransitionIso B hκ hB).symm
  exact e.bijective.comp (hQ.comp hI)

end
end Paper
