import Paper.Condensed.FreeComparison
import Paper.CategoryTheory.SplitKernelPreservation

/-!
# The bounded-to-CompHaus comparison preserves the split kernel

A left adjoint between these additive sheaf categories preserves binary
biproducts. The split-kernel bicone therefore remains a biproduct, so its
first inclusion remains a kernel. The natural free-object comparison then
identifies this kernel with the kernel of the same continuous retraction on
the full site (Proposition 10.16, pp. 72–73).
-/

universe u

open CategoryTheory Limits

namespace Paper

noncomputable section
variable {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
  (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
    Condensed.{u} AddCommGrpCat.{u+1})
  (R : Condensed.{u} AddCommGrpCat.{u+1} ⥤
    Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
  (adj : L ⊣ R)
  (hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
    sheafToPresheaf (coherentTopology CompHaus) AddCommGrpCat ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (boundedCompHaus κ).op)

/-- Extend the bounded split kernel and identify it with the full-site kernel
of the same free retraction, using the natural free-object comparison. -/
def boundedCompHaus_freeKernelIso
    {S T : TestSpaceCategory κ} (i : T ⟶ S) (r : S ⟶ T) (hir : i ≫ r = 𝟙 T) :
    L.obj (kernel (freeCondensedMap hκ r)) ≅ kernel (fullFreeFunctor.map r.hom) := by
  let f := freeCondensedMap hκ r
  let e : SplitEpi f :=
    ⟨freeCondensedMap hκ i, by rw [← freeCondensedMap_comp, hir, freeCondensedMap_id]⟩
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesColimits L := adj.leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts L :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  have : PreservesLimit (parallelPair f 0) L := by
    apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
    refine (isLimitMapConeForkEquiv' L (kernel.condition f)).symm ?_
    exact BinaryBicone.isLimitSndKernelFork
      (isBinaryBilimitOfPreserves L (splitKernelBiconeIsBilimit f e)).isLimit
  let c := fullFreeComparisonNatIso hκ L R adj hR
  exact PreservesKernel.iso L f ≪≫ kernel.mapIso (L.map f)
    (fullFreeFunctor.map r.hom) (c.app S) (c.app T) (c.hom.naturality r)
end
end Paper
