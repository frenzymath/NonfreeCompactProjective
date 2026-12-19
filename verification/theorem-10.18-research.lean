import TargetsCheck

open CategoryTheory CategoryTheory.Limits

universe u

#check CondensedAb.{u}
#check Condensed.freeAb.{u}
#check Stonean.toCondensed.{u}
#check Paper.GlobalCondensedCategory.{u}
#check Condensed.StoneanCompHaus.equivalence
#check Presheaf.coherentExtensiveEquivalence
#check CondensedMod.epi_iff_surjective_on_stonean

-- The native hom universe is u+1, and all colimits of that size exist.
#synth Category.{u+1, u+2} CondensedAb.{u}
#synth HasColimitsOfSize.{u+1, u+1} CondensedAb.{u}
#synth HasFilteredColimitsOfSize.{u+1, u+1} CondensedAb.{u}

-- Check the complete Scheme A statement, not only its type.
example :
    ∃ P : CondensedAb.{u},
      ¬ IsZero P ∧ IsFinitelyPresentable.{u+1} P ∧ Projective P ∧
        ∀ X : Stonean.{u}, ¬ Nonempty (P ≅ Condensed.freeAb.obj X.toCondensed) :=
  Paper.exists_nonfree_compact_projective_condensed

example (S : Stonean.{u}) :
    IsFinitelyPresentable.{u+1} (Condensed.freeAb.obj S.toCondensed) ∧
      Projective (Condensed.freeAb.obj S.toCondensed) :=
  Paper.freeAb_compact_projective S

-- The older global free-object presentation is retained verbatim.
example (X : CompHaus.{u}) :
    Paper.globalFreeCondensedAbelian X = Paper.globalFreeObject X := rfl

#print axioms Paper.boundedCompHaus_largeComparisonAdjunction
#print axioms Paper.fullFreeComparisonNatIso
#print axioms Paper.boundedCompHaus_freeKernelIso
#print axioms Paper.freeAb_compact_projective
#print axioms Paper.exists_nonfree_compact_projective_condensed

-- All thirteen original targets and the preceding global alias remain proved.
#print axioms Paper.Tree.conditional_exclusion
#print axioms Paper.tree_family
#print axioms Paper.adjoin_fixed_external_parameters
#print axioms Paper.three_similar_successors
#print axioms Paper.no_embedding_of_ordinaryRepresentation
#print axioms Paper.exists_ordinary_tree_stage_codes
#print axioms Paper.treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible
#print axioms Paper.exists_booleanRetractionObstruction
#print axioms Paper.finiteBranchRepresentations
#print axioms Paper.topologicalCriterion
#print axioms Paper.boundedSite_comparison_sameFunctor
#print axioms Paper.exists_retractClopenObstruction
#print axioms Paper.exists_nonfree_compact_projective
#print axioms Paper.exists_nonfree_compact_projective_global
