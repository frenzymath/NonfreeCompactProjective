import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Paper.CategoryTheory.SitePair
import Paper.CategoryTheory.SplitKernel

/-!
# Extension to a larger bounded site preserves split kernels

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.16,
the final paragraph of its proof, printed p. 73.

The extension is parameterized by its adjunction with bounded-site restriction,
as in `ColimitPreservation`.  The conclusion is Mathlib's kernel-preservation
property: preservation of the equalizer of `f` and zero.  Since a left adjoint
between categories with zero morphisms preserves zero morphisms, this means
that the image of the kernel inclusion is a kernel of the image of `f`.
The specified section is carried to a section by functoriality.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace Paper

/-- Every left adjoint to bounded-site restriction preserves kernels of split
epimorphisms.

Source: Proposition 10.16, final sentence of the proof, printed p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: the given section exhibits the source object as the direct sum of
`kernel f` and the target object, with the kernel inclusion as the first
summand inclusion and `f` as the second projection.  This is the bilimit
`splitKernelBiconeIsBilimit f e`.  The adjunction makes `L` preserve zero
morphisms, and the standard left-adjoint colimit theorem makes it preserve
binary coproducts.  In preadditive categories these two facts imply preservation of
binary biproducts.  Thus the mapped split-kernel bicone is again a bilimit.
Its first summand inclusion, namely `L.map (kernel.ι f)`, is a kernel of its
second projection, namely `L.map f`.  Identifying this mapped kernel fork
with the image of the original kernel cone proves the stated preservation
property.  Functoriality also gives
`L.map e.section_ ≫ L.map f = 𝟙 (L.obj N)`.

There is no extra assumption of additivity, preservation of all kernels, or
exactness: the necessary direct sum preservation follows from the adjunction.
-/
theorem extension_preserves_split_kernels
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ')
    (L : CondensedAbelianGroups κ hκ ⥤ CondensedAbelianGroups κ' hκ')
    (adj : L ⊣ boundedSiteRestriction hκ hκ' hκκ')
    {M N : CondensedAbelianGroups κ hκ}
    (f : M ⟶ N) (e : SplitEpi f) :
    PreservesLimit (parallelPair f 0) L := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesColimits L := adj.leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts L :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  refine (isLimitMapConeForkEquiv' L (kernel.condition f)).symm ?_
  exact BinaryBicone.isLimitSndKernelFork
    (isBinaryBilimitOfPreserves L (splitKernelBiconeIsBilimit f e)).isLimit

end Paper
