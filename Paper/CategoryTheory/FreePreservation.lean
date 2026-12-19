import Paper.CategoryTheory.SitePair
import Paper.CategoryTheory.FreeEvaluation

/-!
# Free objects and passage to a larger bounded test site

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.16,
printed p. 73, paragraph beginning “The left adjoint preserves colimits”.

We use the auxiliary coefficient universe `u+1` already fixed by Definition
10.4. The restriction functor is supplied with its natural identification
with precomposition on underlying presheaves. This records both its object
and morphism maps, at the universe containing the existing free objects.
The comparison below is the adjoint transpose of the identity generator.
-/

universe u

open CategoryTheory Opposite

namespace Paper

noncomputable section

variable {κ κ' : Cardinal.{u}}
  (hκ : IsUncountableStrongLimit κ) (hκ' : IsUncountableStrongLimit κ')
  (hκκ' : κ < κ')
  (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
    Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1})
  (R : Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1} ⥤
    Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
  (adj : L ⊣ R)
  (hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
    sheafToPresheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
        (boundedSiteInclusion hκκ'.le).op)

/-- The canonical comparison from the extended free object to the larger free object.

Source: Proposition 10.16, printed p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`. Transport `[id_(jX)]` through
the inverse restriction identification, use the smaller free evaluation
equivalence, and take the adjoint transpose. All data are explicit.
-/
noncomputable def freeCondensedExtensionComparison (X : TestSpaceCategory κ) :
    L.obj (freeCondensedAbelian hκ X) ⟶
      freeCondensedAbelian hκ' ((boundedSiteInclusion hκκ'.le).obj X) :=
  (adj.homEquiv _ _).symm
    ((freeCondensedHomEquiv hκ X (R.obj
      (freeCondensedAbelian hκ' ((boundedSiteInclusion hκκ'.le).obj X)))).symm
        (((hR.inv.app _).app (op X))
          (freeCondensedBracket hκ'
            ((boundedSiteInclusion hκκ'.le).obj X)
            ((boundedSiteInclusion hκκ'.le).obj X) (𝟙 _))))

/-- The extension preserves the free object on every smaller test space.

Source: Proposition 10.16, printed p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: For every larger sheaf `G`, compose the adjunction equivalence
`Hom(LZ[X], G) ≃ Hom(Z[X], R G)`, the smaller free evaluation equivalence,
the component of `hR` at `G` and `X`, and the inverse larger free evaluation
equivalence. This gives `Hom(LZ[X], G) ≃ Hom(Z[jX], G)`, naturally in `G`.
Its inverse sends the identity of `Z[jX]` to the displayed comparison map.
Naturality therefore identifies the inverse equivalence with precomposition
by this comparison. Precomposition is consequently bijective for every `G`.
Yoneda, or evaluating these bijections at the two objects and their identity
morphisms, makes the comparison an isomorphism. This includes empty `X`:
the free evaluation property already incorporates the empty-cover sheaf
condition. No nonemptiness, extremal disconnectedness, regularity, or bound
on the coefficient-group cardinalities is assumed.
-/
theorem extension_preserves_free_objects (X : TestSpaceCategory κ) :
    IsIso (freeCondensedExtensionComparison hκ hκ' hκκ' L R adj hR X) := by
  apply isIso_of_coyoneda_map_bijective
  intro G
  let jX := (boundedSiteInclusion hκκ'.le).obj X
  let eR := ((forget AddCommGrpCat).mapIso ((hR.app G).app (op X))).toEquiv
  let e := ((adj.homEquiv (freeCondensedAbelian hκ X) G).trans
    (freeCondensedHomEquiv hκ X (R.obj G))).trans eR
  have he (g : freeCondensedAbelian hκ' jX ⟶ G) :
      e (freeCondensedExtensionComparison hκ hκ' hκκ' L R adj hR X ≫ g) =
        freeCondensedHomEquiv hκ' jX G g := by
    dsimp only [e, Equiv.trans_apply]
    rw [adj.homEquiv_naturality_right, freeCondensedHomEquiv_naturality_right]
    simp only [freeCondensedExtensionComparison, Equiv.apply_symm_apply]
    have hn := ConcreteCategory.congr_hom
      (congrArg (fun η => η.app (op X)) (hR.hom.naturality g))
        (((hR.inv.app _).app (op X)) (freeCondensedBracket hκ' jX jX (𝟙 jX)))
    change ((hR.hom.app G).app (op X))
      (((R.map g).hom.app (op X))
        (((hR.inv.app _).app (op X)) (freeCondensedBracket hκ' jX jX (𝟙 jX)))) =
      g.hom.app (op jX) (((hR.hom.app _).app (op X))
        (((hR.inv.app _).app (op X)) (freeCondensedBracket hκ' jX jX (𝟙 jX)))) at hn
    exact hn.trans (congrArg (g.hom.app (op jX))
      (Iso.inv_hom_id_apply ((hR.app (freeCondensedAbelian hκ' jX)).app (op X)) _))
  apply (e.bijective.of_comp_iff' _).mp
  change Function.Bijective (fun g =>
    e (freeCondensedExtensionComparison hκ hκ' hκκ' L R adj hR X ≫ g))
  simpa only [he] using (freeCondensedHomEquiv hκ' jX G).bijective

/-- The canonical free-object comparison packaged as an isomorphism.

Source: Proposition 10.16, printed p. 73. Its forward map is the explicit
adjoint transpose above; its inverse uses the named isomorphism theorem.
-/
noncomputable def freeCondensedExtensionIso (X : TestSpaceCategory κ) :
    L.obj (freeCondensedAbelian hκ X) ≅
      freeCondensedAbelian hκ' ((boundedSiteInclusion hκκ'.le).obj X) := by
  letI := extension_preserves_free_objects hκ hκ' hκκ' L R adj hR X
  exact asIso (freeCondensedExtensionComparison hκ hκ' hκκ' L R adj hR X)

end
end Paper
