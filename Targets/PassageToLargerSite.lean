import Paper.CategoryTheory.BoundedSiteComparisonWitness
import Paper.CategoryTheory.BoundedSiteFullyFaithful
import Paper.CategoryTheory.SplitKernelPreservation
import Paper.CategoryTheory.BoundedSiteLargeAdjunction
import Paper.CategoryTheory.FreePreservation

/-!
# Passage to a larger bounded test site

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.16 and
its proof, printed pp. 72--73.

The current target is `boundedSite_comparison_sameFunctor`. It places the
actual restriction, its left adjoint and every preservation conclusion in the
same coefficient universe as the existing free objects. The old frozen
`boundedSite_comparison` declaration is retained and proved for compatibility;
its separate conditional free-object clause is not the project target.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

/-- Restriction from the larger bounded test site has a fully faithful left
adjoint preserving colimits, free objects on smaller spaces, and split kernels.

Source: Proposition 10.16, pp. 72--73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The first equality says that `R` is restriction along the opposite of the
identity-on-spaces inclusion `boundedSiteInclusion`: after forgetting only the
sheaf condition, its entire functor is exactly presheaf precomposition. The
adjunction, full and faithful properties, colimit preservation, natural
free-object isomorphism, and split-kernel preservation all concern the same
functor `L`. The coefficient universe is exactly the auxiliary one already
used by `freeCondensedFunctor`; no test-space bound is enlarged. The last
clause uses Mathlib's kernel diagram `parallelPair f 0`, so it preserves the
kernel inclusion as well as its object. A `SplitEpi f` specifies the section.

Proof: Extend underlying presheaves by left Kan extension along the opposite
site inclusion and then sheafify. These universal properties give an adjunction
to restriction. The sites admit small representatives, so the required colimits
exist in the chosen coefficient universe. At a smaller space `U`, the pair
`(U, id)` is terminal in the pointwise Kan index, since the inclusion is full
and faithful; hence the Kan unit is an isomorphism at `U`.

For the sheafified unit, local equality followed by Lemma 10.15 refines equality
of its images to equality on a smaller cover; separatedness of the original
sheaf gives injectivity. Local existence gives representatives on a cover, which
Lemma 10.15 again refines to smaller spaces. Injectivity on their smaller
overlaps makes these representatives compatible, so they glue in the original
sheaf and give surjectivity. Thus the adjunction unit is invertible, and the
adjunction criterion gives full faithfulness. A left adjoint preserves colimits.

For a smaller test space `X`, adjunction and the free-object evaluation property
give naturally `Hom(L(Z[X]), G) ≃ G(X) ≃ Hom(Z[j(X)], G)`. Yoneda gives the
isomorphism, naturally also in `X`, recorded below. Finally the specified
section of a split epimorphism exhibits its source as the direct sum of its
kernel and target. A left adjoint preserves zero objects and binary coproducts,
hence this biproduct decomposition. Its mapped kernel inclusion is therefore
a kernel of the mapped epimorphism, proving preservation of `parallelPair f 0`.
-/
theorem boundedSite_comparison
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ') :
    ∃ (L : CondensedAbelianGroups κ hκ ⥤ CondensedAbelianGroups κ' hκ')
      (adj : L ⊣ boundedSiteRestriction hκ hκ' hκκ'),
      L.Full ∧ L.Faithful ∧ PreservesColimits L ∧
        (∀ {M N : CondensedAbelianGroups κ hκ}
          (f : M ⟶ N) (_e : SplitEpi f),
          PreservesLimit (parallelPair f 0) L) ∧
      (∀
        (L' : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
          Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1})
        (R' : Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1} ⥤
          Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
        (adj' : L' ⊣ R')
        (hR' : ∀ (U : TestSpaceCategory κ),
          R' ⋙
              (sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat
                ⋙ (evaluation (TestSpaceCategory κ)ᵒᵖ AddCommGrpCat.{u+1}).obj (op U)) ≅
            sheafToPresheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat ⋙
              (evaluation (TestSpaceCategory κ')ᵒᵖ AddCommGrpCat.{u+1}).obj
                (op ((boundedSiteInclusion hκκ'.le).obj U)))
        (X : TestSpaceCategory κ),
        Nonempty (L'.obj (freeCondensedAbelian hκ X) ≅
          freeCondensedAbelian hκ' ((boundedSiteInclusion hκκ'.le).obj X))) := by
  let L := boundedSiteExtension hκ hκ' hκκ'
  let adj := boundedSiteExtensionAdjunction hκ hκ' hκκ'
  obtain ⟨hfull, hfaithful⟩ := boundedSite_leftAdjoint_full_faithful hκ hκ' hκκ' L adj
  refine ⟨L, adj, hfull, hfaithful, adj.leftAdjoint_preservesColimits, ?_, ?_⟩
  · intro M N f e
    exact extension_preserves_split_kernels hκ hκ' hκκ' L adj f e
  · intro L' R' adj' hR' X
    let jX := (boundedSiteInclusion hκκ'.le).obj X
    let Z := freeCondensedAbelian hκ' jX
    let c : L'.obj (freeCondensedAbelian hκ X) ⟶ Z :=
      (adj'.homEquiv _ _).symm
        ((freeCondensedHomEquiv hκ X (R'.obj Z)).symm
          (((hR' X).inv.app Z) (freeCondensedBracket hκ' jX jX (𝟙 jX))))
    have : IsIso c := by
      apply isIso_of_coyoneda_map_bijective
      intro G
      let eR := ((forget AddCommGrpCat).mapIso ((hR' X).app G)).toEquiv
      let e := ((adj'.homEquiv (freeCondensedAbelian hκ X) G).trans
        (freeCondensedHomEquiv hκ X (R'.obj G))).trans eR
      have he (g : Z ⟶ G) : e (c ≫ g) = freeCondensedHomEquiv hκ' jX G g := by
        dsimp only [e, Equiv.trans_apply]
        rw [adj'.homEquiv_naturality_right, freeCondensedHomEquiv_naturality_right]
        simp only [c, Equiv.apply_symm_apply]
        have hn := ConcreteCategory.congr_hom ((hR' X).hom.naturality g)
          (((hR' X).inv.app Z) (freeCondensedBracket hκ' jX jX (𝟙 jX)))
        change ((hR' X).hom.app G)
          (((R'.map g).hom.app (op X))
            (((hR' X).inv.app Z) (freeCondensedBracket hκ' jX jX (𝟙 jX)))) =
          g.hom.app (op jX) (((hR' X).hom.app Z)
            (((hR' X).inv.app Z) (freeCondensedBracket hκ' jX jX (𝟙 jX)))) at hn
        exact hn.trans (congrArg (g.hom.app (op jX))
          (Iso.inv_hom_id_apply ((hR' X).app Z) _))
      apply (e.bijective.of_comp_iff' _).mp
      change Function.Bijective (fun g => e (c ≫ g))
      simpa only [he] using (freeCondensedHomEquiv hκ' jX G).bijective
    exact ⟨asIso c⟩

/-- Restriction to the smaller test site has a fully faithful left adjoint
preserving colimits, free abelian sheaves on smaller spaces, and split kernels.

Source: Proposition 10.16, printed pp. 72--73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

All clauses concern the same existential functor `L`. Both sheaf categories use
exactly the coefficient universe of the existing `freeCondensedAbelian`.
The natural isomorphism `hR` identifies the whole underlying right-adjoint
functor with precomposition by the site inclusion, including all restriction
maps and natural-transformation components. Thus `R` is actual restriction,
up to coherent natural isomorphism, and is asserted to exist along with `L`.

Proof: construct restriction, left Kan extension followed by sheafification,
and their adjunction in this coefficient universe. The small-cover refinement
argument makes its unit invertible, yielding full faithfulness. The adjunction
implies colimit preservation. For each smaller `X`, the free evaluation
property and this same adjunction identify maps from `L(Z[X])` to `G` with
sections of `G` at `jX`; Yoneda gives the free-object isomorphism. Finally a
specified section expresses a split epimorphism as the second projection from
the direct sum of its kernel and target. The left adjoint preserves zero
morphisms and binary coproducts, hence binary biproducts. The mapped first
summand inclusion is therefore a kernel of the mapped second projection.
This proves preservation of the actual kernel cone `parallelPair f 0`.
-/
theorem boundedSite_comparison_sameFunctor
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ') :
    ∃ (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
        Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1})
      (R : Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1} ⥤
        Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
      (_adj : L ⊣ R)
      (_hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
        sheafToPresheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat ⋙
          (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
            (boundedSiteInclusion hκκ'.le).op),
      L.Full ∧ L.Faithful ∧ PreservesColimits L ∧
        (∀ (X : TestSpaceCategory κ),
          Nonempty (L.obj (freeCondensedAbelian hκ X) ≅
            freeCondensedAbelian hκ' ((boundedSiteInclusion hκκ'.le).obj X))) ∧
        (∀ {M N : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}}
          (f : M ⟶ N) (_e : SplitEpi f),
          PreservesLimit (parallelPair f 0) L) := by
  exact boundedSiteComparisonWitness_exists hκ hκ' hκκ'

end Paper
