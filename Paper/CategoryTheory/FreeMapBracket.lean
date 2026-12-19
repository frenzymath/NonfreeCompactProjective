import Paper.CategoryTheory.FreeCondensed

/-!
# Free condensed maps on brackets

Source: the functoriality in Definition 10.4, pp. 66--67 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

/-- Postcomposition sends the bracket of `g` to the bracket of `g ≫ f`.

Source: Definition 10.4, pp. 66--67. Proof: the raw free-presheaf map sends
each generator `g` to `g ≫ f`; naturality of the sheafification unit transfers
this formula to the sheafified brackets. No injectivity of the unit is used.
-/
theorem freeCondensedMap_bracket {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) {Y Y' : TestSpaceCategory κ}
    (f : Y ⟶ Y') (U : TestSpaceCategory κ) (g : U ⟶ Y) :
    (freeCondensedMap hκ f).hom.app (op U) (freeCondensedBracket hκ Y U g) =
      freeCondensedBracket hκ Y' U (g ≫ f) := by
  let : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  have hn := congrArg
    (fun η ↦ η.app (op U) (FreeAbelianGroup.of (ULift.up g)))
    (toSheafify_naturality (generatedTopology κ hκ.1.le)
      ((freePresheafFunctor (κ := κ)).map f))
  change (toSheafify (generatedTopology κ hκ.1.le) (freePresheaf Y')).app (op U)
      (((freePresheafFunctor (κ := κ)).map f).app (op U)
        (FreeAbelianGroup.of (ULift.up g))) = _ at hn
  have hf : ((freePresheafFunctor (κ := κ)).map f).app (op U)
      (FreeAbelianGroup.of (ULift.up g)) = FreeAbelianGroup.of (ULift.up (g ≫ f)) := by
    change FreeAbelianGroup.map
      (fun x : ULift.{u+1} (U ⟶ Y) ↦ ULift.up (x.down ≫ f))
      (FreeAbelianGroup.of (ULift.up g)) = FreeAbelianGroup.of (ULift.up (g ≫ f))
    exact FreeAbelianGroup.map_of_apply _
  rw [hf] at hn
  exact hn.symm

end Paper
