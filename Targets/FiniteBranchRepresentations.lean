import Paper.CategoryTheory.FiniteBranchExistence

/-!
# Finite branch representations of free condensed morphisms

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.11, pp. 69–70.
The canonical map identifies the value of the free condensed abelian group at
the one-point test space with the ordinary free abelian group on its points.
When the source test space is extremally disconnected, every morphism between
free objects has a finite branch representation, with the stated formula at
each point. All spaces belong to the same site with fixed cardinal bound `κ`.
-/

universe u

open CategoryTheory Opposite
open scoped BigOperators

namespace Paper

/-- Lemma 10.11: the point value is the ordinary free abelian group, and maps
from a free object on an extremally disconnected space have finite branches.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.11, p. 69,
with proof on p. 70; finite branch representations are Definition 10.10, p. 69.
The first conjunct is bijectivity of the specified additive homomorphism
sending the ordinary generator `y` to the sheaf bracket of the point map at
`y`. The inverse of this canonical identification reads the second conjunct's
formula in the ordinary free abelian group on the actual points of `Y`.
The formula holds for every finite branch representation of the morphism.

Proof of (i): let `F_Y` be the free abelian presheaf before sheafification.
Local existence represents every section of `Z[Y](∗)` over a finite cover of
`∗`. Some member of this cover is nonempty. Choose a point in it and pull
the representative back along the corresponding map from `∗`. The cover map
composed with this point map is the identity of `∗`, so naturality of the
sheafification unit gives a representative already in `F_Y(∗)`. For two raw
representatives with equal sheaf images, local equality gives a cover on
which they agree. Pulling back along a point of a nonempty member proves
their equality on `∗`. Thus the unit on `∗` is bijective. Continuous maps
`∗ → Y` are precisely points of `Y`, and the auxiliary lift of their type
does not change the free group. This identifies the resulting canonical
homomorphism with `freeCondensedPointLift` and proves the first conjunct.

Proof of (ii): the morphism corresponds to the section `φ_X([id_X])` of
`Z[Y](X)`. Local existence for sheafification expresses this section on each
member of a finite jointly surjective cover as a finite integral sum of
continuous maps to `Y`. By Lemma 10.8, extremal disconnectedness of `X`
splits the surjection from the finite disjoint union of the cover members.
The inverse images of the summands under a section give a finite clopen
partition of `X`. Pulling each local sum back to its partition piece gives
the coefficients, branches, and section equalities of a finite branch
representation. This proves its existence.

For any such representation and any point of a piece, restrict its defining
section equality along the map from `∗` to that point of the piece.
Naturality of `φ` identifies the restricted left side with `φ_∗([x])`.
Naturality of the sheafification unit restricts each branch bracket `[f_a]`
to the bracket `[f_a(x)]`. Restriction preserves addition and integer
multiples, so the equality is the required finite sum in `Z[Y](∗)`.
Applying the inverse additive identification from (i), which sends each
point bracket to its ordinary free generator, gives the displayed formula.
No point of `Y` is chosen. Empty spaces, empty pieces, empty branch sums,
zero coefficients, and repeated or cancelling branches are all allowed.
-/
theorem finiteBranchRepresentations {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X Y : TestSpaceCategory κ) :
    Function.Bijective (freeCondensedPointLift hκ Y) ∧
      (ExtremallyDisconnected X.obj →
        ∀ φ : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ Y,
          Nonempty (FiniteBranchRepresentation hκ φ) ∧
            ∀ (R : FiniteBranchRepresentation hκ φ) (i : Fin R.pieceCount)
              (x : (clopenTestSpace X (R.piece i)).obj),
              (freeCondensedPointEquiv hκ Y).symm
                  (φ.hom.app (op (pointTestSpace hκ))
                    (freeCondensedBracket hκ X (pointTestSpace hκ)
                      (testSpacePointMap hκ X x.val))) =
                ∑ a, R.coeff i a • FreeAbelianGroup.of ((R.branch i a).hom x)) := by
  refine ⟨freeCondensedPointLift_bijective hκ Y, ?_⟩
  intro hX
  exact @finiteBranchRepresentation_exists_and_pointwise κ hκ X Y hX

end Paper
