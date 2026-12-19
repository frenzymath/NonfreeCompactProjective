import Paper.Topology.PointMaps

/-!
# Restricting a free generator to a point

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 10.11(ii),
p. 70. The restriction maps in the sheaf `Z[Y]` are induced by precomposition
on the free presheaf, so restricting the generator represented by `f : U ⟶ Y`
along a point `x : ∗ ⟶ U` gives the generator represented by `x ≫ f`.  The
point-map bijection identifies this composite with the constant point map whose
value is `f(x)`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

/--
Restriction of a free generator along a point is the generator of the composite
point map, and hence the generator of the corresponding point of the target.

Source: the proof of Lemma 10.11(ii), `literature/nonfree_tree_algebra_lecture.pdf`,
p. 70.

Proof: Write `J` for the generated topology and `F_Y` for the raw free presheaf.
The sheafification unit `F_Y ⟶ Z[Y]` is natural in the test-space variable.
The restriction of the generator `FreeAbelianGroup.of (ULift.up f)` along `x`
in `F_Y` is
`FreeAbelianGroup.of (ULift.up (x ≫ f))`, by the Yoneda/free-group construction
and functoriality of precomposition.  Applying naturality of the unit therefore
gives the first equality in the chain.  The composite `x ≫ f` and the constant
map `testSpacePointMap hκ Y (f.hom (x.hom PUnit.unit))` are maps from the
singleton to `Y` with the same value at `PUnit.unit`; `pointMap_bijective` (or
`pointMapEquiv`) makes them equal.  Congruence of `freeCondensedBracket` gives
the second equality. If `Y` or `U` is empty, there are no such `f` and `x`
together. No nonemptiness or extremal-disconnectedness hypothesis is used.
-/
theorem freeCondensedBracket_restrict_point {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y U : TestSpaceCategory κ)
    (f : U ⟶ Y) (x : pointTestSpace hκ ⟶ U) :
    (freeCondensedAbelian hκ Y).obj.map x.op
        (freeCondensedBracket hκ Y U f) =
      freeCondensedBracket hκ Y (pointTestSpace hκ) (x ≫ f) ∧
    freeCondensedBracket hκ Y (pointTestSpace hκ) (x ≫ f) =
      freeCondensedBracket hκ Y (pointTestSpace hκ)
        (testSpacePointMap hκ Y (f.hom (x.hom PUnit.unit))) := by
  let : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  constructor
  · exact ((toSheafify (generatedTopology κ hκ.1.le)
      (freePresheaf (κ := κ) Y)).naturality_apply x.op
      (FreeAbelianGroup.of (ULift.up f))).symm
  · apply congrArg (freeCondensedBracket hκ Y (pointTestSpace hκ))
    exact (pointMap_bijective hκ Y).1 rfl

end Paper
