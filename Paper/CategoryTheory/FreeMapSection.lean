import Paper.CategoryTheory.FreeEvaluation

/-!
# Morphisms from a free condensed abelian group as sections

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.4 and its following
paragraph, p. 67; Definition 10.10, p. 69; proof of Lemma 10.11(ii), p. 70.

The correspondence sends a morphism `Z[X] ⟶ Z[Y]` to its value on the identity generator
over `X`. All objects use the same fixed cardinal bound, including empty test spaces.
-/

universe u

open CategoryTheory Opposite

namespace Paper

/-- Evaluation on the identity generator, as in the universal property following
Definition 10.4, p. 67 of `literature/nonfree_tree_algebra_lecture.pdf`.
This is the section associated to a morphism in Definition 10.10, p. 69. -/
noncomputable def freeCondensedMapSection {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X Y : TestSpaceCategory κ)
    (φ : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ Y) :
    (freeCondensedAbelian hκ Y).obj.obj (op X) :=
  φ.hom.app (op X) (freeCondensedBracket hκ X X (𝟙 X))

/-- Maps `Z[X] ⟶ Z[Y]` are in bijection with sections of `Z[Y]` over `X`, by evaluation
on `[id_X]`.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the universal property after
Definition 10.4, p. 67, specialized as in Definition 10.10, p. 69, and the proof of
Lemma 10.11(ii), p. 70.

Proof: Put `M = Z[Y]`. Given `m ∈ M(X)`, define a homomorphism from the free presheaf
at each test space `U` by sending the generator for `f : U ⟶ X` to `M.map f.op m`.
The free abelian group universal property extends this assignment uniquely to a
homomorphism. For `a : V ⟶ U`, functoriality gives
`M.map a.op (M.map f.op m) = M.map (a ≫ f).op m`, so these homomorphisms are natural.
Since `M` is a sheaf, the universal property of sheafification extends this presheaf
map uniquely to a morphism `Z[X] ⟶ M`. Its value on `[id_X]` is `m` by the identity
law, proving surjectivity. Conversely, naturality of any morphism, together with
naturality of the sheafification unit, forces its value on each generator `[f]` to be
the restriction along `f` of its value on `[id_X]`. Thus morphisms having the same
identity-generator value agree on the free presheaf, and uniqueness of extension
through sheafification makes them equal, proving injectivity. This is the universal
property recorded in node `paper-10.9-free-evaluation`, specialized to `M = Z[Y]`.
No nonemptiness or extremal-disconnectedness hypothesis is used.
-/
theorem freeCondensedMapSection_bijective {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X Y : TestSpaceCategory κ) :
    Function.Bijective (freeCondensedMapSection hκ X Y) := by
  exact freeCondensedEvaluation_bijective hκ X (freeCondensedAbelian hκ Y)

/-- The section correspondence of Definition 10.10, p. 69 of
`literature/nonfree_tree_algebra_lecture.pdf`, packaged as an equivalence.
Its forward map is explicitly evaluation at the identity generator; its inverse
uses the bijectivity theorem rather than any unspecified object data. -/
noncomputable def freeCondensedMapSectionEquiv {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X Y : TestSpaceCategory κ) :
    (freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ Y) ≃
      (freeCondensedAbelian hκ Y).obj.obj (op X) :=
  Equiv.ofBijective (freeCondensedMapSection hκ X Y)
    (freeCondensedMapSection_bijective hκ X Y)

end Paper
