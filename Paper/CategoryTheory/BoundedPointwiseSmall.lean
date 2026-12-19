import Paper.CategoryTheory.BoundedLeftKan
import Paper.CategoryTheory.SitePair

/-!
# Left Kan extension evaluated on a smaller test space

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Proposition 10.16,
the paragraph beginning “At a smaller test space U”, printed p. 72.

The indexing category is `CostructuredArrow j.op (op (j.obj U))`. Its objects are
maps `U → j(V)`, and a morphism from `(V, f)` to `(V', f')` is a map `V' → V`
with `f = j(h) ∘ f'`. Thus the identity arrow at `U` is terminal, rather than
initial. The Kan unit is an isomorphism before sheafification, naturally both in
the smaller test space and in the abelian presheaf.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

/-- The pointwise colimit formula at a smaller test space.

Source: proof of Proposition 10.16, p. 72. The diagram sends an arrow
`U → j(V)` to `F(V)`, with restriction maps on morphisms. This is Mathlib's
canonical comparison for the chosen left Kan extension, specialized to `j.op`.
-/
noncomputable def boundedPresheafExtensionObjIsoColimit
    {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') (F : AbelianPresheaf κ)
    (U : TestSpaceCategory κ) :
    ((boundedPresheafExtension hκκ').obj F).obj
        (op ((boundedSiteInclusion hκκ').obj U)) ≅
      colimit (CostructuredArrow.proj (boundedSiteInclusion hκκ').op
        (op ((boundedSiteInclusion hκκ').obj U)) ⋙ F) :=
  (boundedSiteInclusion hκκ').op.leftKanExtensionObjIsoColimit F
    (op ((boundedSiteInclusion hκκ').obj U))

/-- The identity arrow at a smaller test space is terminal in the Kan indexing category.

Source: proof of Proposition 10.16, p. 72. Fullness lifts each indexing arrow
to a morphism of smaller spaces, which gives a morphism to the identity object;
faithfulness makes that lift unique. Mathlib's `mkIdTerminal` implements this
construction, including when `U` is empty.
-/
noncomputable def boundedPresheafExtensionIdentityIsTerminal
    {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') (U : TestSpaceCategory κ) :
    IsTerminal (CostructuredArrow.mk (S := (boundedSiteInclusion hκκ').op)
      (Y := op U) (𝟙 (op ((boundedSiteInclusion hκκ').obj U)))) := by
  have : (boundedSiteInclusion hκκ').Full :=
    (boundedSiteInclusionFullyFaithful hκκ').full
  have : (boundedSiteInclusion hκκ').Faithful :=
    (boundedSiteInclusionFullyFaithful hκκ').faithful
  exact CostructuredArrow.mkIdTerminal

/-- The presheaf-level Kan unit is an isomorphism, naturally in presheaves and test spaces.

Source: proof of Proposition 10.16, p. 72, “Thus the unit gives
`F(U) ≅ F'(U)`, naturally for smaller test spaces.”

Proof: evaluate at a presheaf `F` and a smaller test space `U`. The pointwise
formula identifies the value of the extension with the colimit of `F(V)` over
maps `U → j(V)`. The identity object is terminal, by full faithfulness of the
inclusion. A colimit over a category with a terminal object is its value at
that object, and its canonical inclusion is an isomorphism. The Kan unit at
`U` is exactly this inclusion, so it is an isomorphism. A natural transformation
is an isomorphism if all its components are; applying this first in `U` and
then in `F` proves the claim. Mathlib's fully faithful `lanUnit` instance
packages this argument. No sheaf condition or strong-limit assumption is used.
-/
@[instance] theorem boundedPresheafExtensionUnit_isIso
    {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') :
    IsIso (boundedPresheafExtensionUnit hκκ') := by
  have : (boundedSiteInclusion hκκ').Full :=
    (boundedSiteInclusionFullyFaithful hκκ').full
  have : (boundedSiteInclusion hκκ').Faithful :=
    (boundedSiteInclusionFullyFaithful hκκ').faithful
  dsimp only [boundedPresheafExtensionUnit]
  exact Functor.coreflective (H := AddCommGrpCat.{u}) (boundedSiteInclusion hκκ').op

end Paper
