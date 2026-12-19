import Paper.CategoryTheory.BoundedSiteLargeAdjunction
import Paper.CategoryTheory.FreePreservation
import Paper.CategoryTheory.SplitKernelPreservation

/-!
# Comparison witness for global bounded representatives

Sandbox preview only. Source: Proposition 10.16, pp. 72--73.
This reusable existence proof uses primitive adjunction, free comparison and
split-kernel constructions. It imports no target declaration or target module.
-/

universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace Paper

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
theorem boundedSiteComparisonWitness_exists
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
  obtain ⟨L, R, adj, hR, hfull, hfaithful⟩ :=
    boundedSite_largeComparisonAdjunction hκ hκ' hκκ'
  refine ⟨L, R, adj, hR, hfull, hfaithful, adj.leftAdjoint_preservesColimits, ?_, ?_⟩
  · intro X
    exact ⟨freeCondensedExtensionIso hκ hκ' hκκ' L R adj hR X⟩
  · intro M N f e
    have : L.IsLeftAdjoint := adj.isLeftAdjoint
    have : PreservesColimits L := adj.leftAdjoint_preservesColimits
    have : PreservesBinaryBiproducts L :=
      preservesBinaryBiproducts_of_preservesBinaryCoproducts L
    apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
    refine (isLimitMapConeForkEquiv' L (kernel.condition f)).symm ?_
    exact BinaryBicone.isLimitSndKernelFork
      (isBinaryBilimitOfPreserves L (splitKernelBiconeIsBilimit f e)).isLimit


end Paper
