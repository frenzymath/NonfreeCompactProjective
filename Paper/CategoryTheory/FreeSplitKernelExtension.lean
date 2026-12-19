import Paper.CategoryTheory.FreeExtensionNaturality
import Paper.CategoryTheory.GlobalCondensedPresentation

/-!
# Extension of the split kernel of a free retraction

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.16,
printed pp. 72--73, and its application to Theorem 10.18 on p. 74.
The comparison uses the same chosen extension as the global category and
identifies the kernel of the same continuous map at the larger bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace Paper

/-- The chosen extension carries the split kernel of `Z[r]` to the kernel
of `Z[r]` at the larger bound.

Source: Proposition 10.16, printed pp. 72--73.
Proof: the free map of `i` is a specified section of the free map of `r`.
The chosen extension therefore preserves its kernel by Proposition 10.16.
Compose the kernel-preservation isomorphism with the kernel isomorphism
induced by the natural free-object comparison on its source and target.
The comparison square commutes by its identity-generator normalization.
-/
noncomputable def globalBoundedExtension_freeKernelIso
    {κ μ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hμ : IsUncountableStrongLimit μ) (h : κ < μ)
    {S T : TestSpaceCategory κ} (i : T ⟶ S) (r : S ⟶ T)
    (hir : i ≫ r = 𝟙 T) :
    (globalBoundedExtension hκ hμ h).obj (kernel (freeCondensedMap hκ r)) ≅
      kernel (freeCondensedMap hμ ((boundedSiteInclusion h.le).map r)) := by
  let L := globalBoundedExtension hκ hμ h
  let R := globalBoundedRestriction hκ hμ h
  let adj := globalBoundedExtensionAdjunction hκ hμ h
  let hR := globalBoundedRestrictionIso hκ hμ h
  let f := freeCondensedMap hκ r
  let e : SplitEpi f :=
    ⟨freeCondensedMap hκ i, by rw [← freeCondensedMap_comp, hir, freeCondensedMap_id]⟩
  let : L.IsLeftAdjoint := adj.isLeftAdjoint
  let : PreservesLimit (parallelPair f 0) L :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (boundedSiteComparisonWitness_exists hκ hμ h))))).2.2.2.2 f e
  let c := freeCondensedExtensionNatIso hκ hμ h L R adj hR
  exact PreservesKernel.iso L f ≪≫
    kernel.mapIso (L.map f) (freeCondensedMap hμ ((boundedSiteInclusion h.le).map r))
      (c.app S) (c.app T) (c.hom.naturality r)

end Paper
