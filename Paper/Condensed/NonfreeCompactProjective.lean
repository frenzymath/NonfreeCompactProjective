import Paper.SetTheory.LargerStrongLimit
import Paper.Condensed.KernelComparison
import Paper.Condensed.CompactProjective
import Targets.TopologicalCriterion
import Targets.RetractionOfSpaces

/-!
# Theorem 10.18 in Mathlib's category of condensed abelian groups

Use the retract with the clopen obstruction from Proposition 10.17.
On the full CompHaus site, take the kernel of its induced free retraction;
this is a retract of the free object on the Stonean source, hence compact
and projective. For each proposed Stonean basis, choose a strong-limit bound
containing that basis and both spaces. Theorem 10.14 excludes the bounded
isomorphism; the fully faithful extension and its split-kernel comparison
exclude the full-site isomorphism. The same comparison reflects nonzeroness.
Finally change coefficients back to Mathlib's `CondensedAb`.

Compactness is `IsFinitelyPresentable.{u+1}`, the native hom universe of
`CondensedAb.{u}`, and the Stonean quantifier has no cardinal bound.
-/

universe u

open CategoryTheory Limits

namespace Paper

noncomputable section

private abbrev E : CondensedAb.{u} ≌ Condensed.{u} AddCommGrpCat.{u+1} :=
  condensedAbGroupEquivalence

/-- Apply the bounded obstruction at a bound containing the arbitrary proposed
Stonean basis. Full faithfulness reflects the forbidden isomorphism and zero object. -/
theorem fullFreeKernel_obstruction
    (S T : Stonean.{u}) (i : C(T, S)) (r : C(S, T))
    (hobs : RetractClopenObstruction i r) (X : Stonean.{u}) :
    ¬ IsZero (kernel (fullFreeFunctor.map (CompHausLike.ofHom _ r))) ∧
      ¬ Nonempty (kernel (fullFreeFunctor.map (CompHausLike.ofHom _ r)) ≅
        globalFreeGroup X.compHaus) := by
  obtain ⟨κ, hκ, hbound⟩ := exists_uncountableStrongLimit_gt
    (max (max (Cardinal.mk S) (Cardinal.mk T)) (Cardinal.mk X))
  let Sκ : TestSpaceCategory κ :=
    ⟨S.compHaus, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hbound⟩
  let Tκ : TestSpaceCategory κ :=
    ⟨T.compHaus, ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hbound⟩
  let Xκ : TestSpaceCategory κ := ⟨X.compHaus, (le_max_right _ _).trans_lt hbound⟩
  let iκ : Tκ ⟶ Sκ := ObjectProperty.homMk (CompHausLike.ofHom _ i)
  let rκ : Sκ ⟶ Tκ := ObjectProperty.homMk (CompHausLike.ofHom _ r)
  have hir : iκ ≫ rκ = 𝟙 Tκ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    exact hobs.retract
  obtain ⟨hz, _, _, _, hnf⟩ := topologicalCriterion hκ Sκ Tκ iκ rκ hobs
  obtain ⟨L, R, adj, hR, hfull, hfaithful⟩ :=
    boundedCompHaus_largeComparisonAdjunction hκ
  have : L.Full := hfull
  have : L.Faithful := hfaithful
  let e := boundedCompHaus_freeKernelIso hκ L R adj hR iκ rκ hir
  constructor
  · intro h
    exact hz (IsZero.of_full_of_faithful_of_isZero L _ (h.of_iso e))
  · rintro ⟨φ⟩
    apply hnf Xκ inferInstance
    exact ⟨L.preimageIso (e ≪≫ φ ≪≫ (fullFreeComparisonIso hκ L R adj hR Xκ).symm)⟩

/-- Theorem 10.18 in Mathlib's category of condensed abelian groups, with compactness
for every filtered diagram small in the native hom universe. -/
theorem exists_nonfree_compact_projective_condensed :
    ∃ P : CondensedAb.{u}, ¬ IsZero P ∧ IsFinitelyPresentable.{u+1} P ∧ Projective P ∧
      ∀ X : Stonean.{u}, ¬ Nonempty (P ≅ Condensed.freeAb.obj X.toCondensed) := by
  classical
  obtain ⟨S, T, i, r, hobs⟩ := exists_retractClopenObstruction.{u}
  let i' : T.compHaus ⟶ S.compHaus := CompHausLike.ofHom _ i
  let r' : S.compHaus ⟶ T.compHaus := CompHausLike.ofHom _ r
  have hir : i' ≫ r' = 𝟙 T.compHaus := by
    apply ConcreteCategory.hom_ext
    exact hobs.retract
  let f := fullFreeFunctor.map r'
  let e : SplitEpi f :=
    ⟨fullFreeFunctor.map i', by rw [← Functor.map_comp, hir, fullFreeFunctor.map_id]⟩
  let Q := kernel f
  let ret : Retract Q (globalFreeGroup S.compHaus) :=
    ⟨kernel.ι f, splitKernelProjection f e, kernel_ι_splitKernelProjection f e⟩
  obtain ⟨hc, hp⟩ := freeAb_compact_projective S
  have : IsFinitelyPresentable.{u+1} (Condensed.freeAb.obj S.toCondensed) := hc
  have : Projective (Condensed.freeAb.obj S.toCondensed) := hp
  have : Fact Cardinal.aleph0.{u+1}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsFinitelyPresentable.{u+1} (globalFreeGroup S.compHaus) :=
    isCardinalPresentable_of_equivalence
      (Condensed.freeAb.obj S.toCondensed) Cardinal.aleph0.{u+1} E
  have : Projective (globalFreeGroup S.compHaus) := E.toAdjunction.map_projective _ hp
  have : IsFinitelyPresentable.{u+1} Q := ret.isCardinalPresentable Cardinal.aleph0.{u+1}
  have hq : Projective Q := ret.projective
  refine ⟨E.inverse.obj Q, ?_,
    isCardinalPresentable_of_equivalence Q Cardinal.aleph0.{u+1} E.symm,
    E.symm.toAdjunction.map_projective Q hq, ?_⟩
  · intro hz
    exact (fullFreeKernel_obstruction S T i r hobs S).1
      (IsZero.of_full_of_faithful_of_isZero E.inverse Q hz)
  · intro X ⟨φ⟩
    apply (fullFreeKernel_obstruction S T i r hobs X).2
    exact ⟨(E.counitIso.app Q).symm ≪≫ E.functor.mapIso φ⟩

end
end Paper
