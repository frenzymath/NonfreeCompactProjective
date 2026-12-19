import Paper.CategoryTheory.GlobalFreeData
import Paper.CategoryTheory.FreeCondensedFiniteCoproducts
import Paper.CategoryTheory.FreeCondensedEmpty

/-!
# The global free object on an empty compact Hausdorff space

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the empty-cover sheaf
condition after Definition 10.2, the finite-disjoint-union formula after
Definition 10.4, and the common-bound assembly in §10.5, pp. 66--67 and 73.
The statement uses categorical `IsZero` and does not assume a chosen global
zero object or a global additive-category instance.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace Paper

/-- The explicit global free object on every empty compact Hausdorff space
is a zero object.

Source: Definitions 10.2--10.4 and §10.5, pp. 66--67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: At any admissible bound `κ`, form the bounded finite disjoint union
of the empty family of test spaces. Its underlying space is empty and its
free sheaf is zero by `freeCondensedFiniteCoproduct_isZero_of_isEmpty`.
The unique maps between this space and `X` are continuous, since each domain
is empty; their composites are the identities by extensionality on empty
types. They give an isomorphism in the bounded full subcategory. The bounded
free functor takes it to an isomorphism, so `Z_κ[X]` is zero as well.

Let `A` be the chosen bounded representative defining `globalFreeObject X`,
and let `B` be any global object, regarded as its bounded representative
(the localization does not change objects). Choose an uncountable
strong-limit `μ` strictly above both bounds. Proposition 10.16 identifies
the extension of `A.obj` with `Z_μ[X]`, which is zero by the preceding
argument. The common-bound equivalences `globalCondensedHomEquiv A B` and
`globalCondensedHomEquiv B A` identify the global hom-sets with bounded
hom-sets respectively out of and into this zero object. Both bounded
hom-sets have exactly one element, including existence, because the bounded
category is an abelian sheaf category. Transfer their unique-element
structures along the two equivalences. Since `B` was arbitrary, these are
exactly the two unique-map conditions in categorical `IsZero`, proving
the assertion. No point of `X`, no greatest bound, and no chosen global
zero or additive structure is used.
-/
theorem globalFreeObject_isZero_of_isEmpty (X : CompHaus.{u}) [IsEmpty X] :
    IsZero (globalFreeObject X) := by
  classical
  let A : BoundedCondensedRepresentative :=
    ⟨globalFreeBound X, globalFreeBound_strongLimit X,
      freeCondensedAbelian (globalFreeBound_strongLimit X)
        (globalFreeBoundedSpace X)⟩
  change IsZero A.toGlobal
  let Bfree (κ : Cardinal.{u}) (hκ : IsUncountableStrongLimit κ)
      (h : globalFreeBound X < κ) :
      IsZero ((globalBoundedExtension (globalFreeBound_strongLimit X) hκ h).obj A.obj) := by
    let T : TestSpaceCategory κ :=
      (boundedSiteInclusion h.le).obj (globalFreeBoundedSpace X)
    let : IsEmpty (T.obj : Type u) := ⟨fun t ↦ isEmptyElim (show X from t)⟩
    have hT := freeCondensedAbelian_isZero_of_isEmpty hκ T
    have he := globalBoundedExtensionFreeIso
      (globalFreeBound_strongLimit X) hκ h (globalFreeBoundedSpace X)
    exact hT.of_iso he
  apply IsZero.mk
  · intro Y
    let B : BoundedCondensedRepresentative :=
      (CategoryTheory.Localization.Construction.objEquiv
        globalCondensedTransitions).symm Y
    let μ := globalFreeCommonBound A.bound B.bound
    let hμ := globalFreeCommonBound_strongLimit A.bound B.bound
    let hAμ := globalFreeCommonBound_left A.bound B.bound
    let hBμ := globalFreeCommonBound_right A.bound B.bound
    let hA0 := Bfree μ hμ hAμ
    let e := globalCondensedHomEquiv A B hμ hAμ hBμ
    rcases hA0.unique_to ((globalBoundedExtension B.hbound hμ hBμ).obj B.obj) with ⟨hu⟩
    let : Unique ((globalBoundedExtension A.hbound hμ hAμ).obj A.obj ⟶
        (globalBoundedExtension B.hbound hμ hBμ).obj B.obj) := hu
    have heq : B.toGlobal = Y := by
      change (CategoryTheory.Localization.Construction.objEquiv
        globalCondensedTransitions).toFun
        ((CategoryTheory.Localization.Construction.objEquiv
          globalCondensedTransitions).symm Y) = Y
      exact (CategoryTheory.Localization.Construction.objEquiv
        globalCondensedTransitions).apply_symm_apply Y
    let eY : (A.toGlobal ⟶ Y) ≃ (A.toGlobal ⟶ B.toGlobal) :=
      Equiv.cast (congrArg (fun Z ↦ A.toGlobal ⟶ Z) heq.symm)
    exact ⟨(eY.trans e.symm).unique⟩
  · intro Y
    let B : BoundedCondensedRepresentative :=
      (CategoryTheory.Localization.Construction.objEquiv
        globalCondensedTransitions).symm Y
    let μ := globalFreeCommonBound A.bound B.bound
    let hμ := globalFreeCommonBound_strongLimit A.bound B.bound
    let hAμ := globalFreeCommonBound_left A.bound B.bound
    let hBμ := globalFreeCommonBound_right A.bound B.bound
    let hA0 := Bfree μ hμ hAμ
    let e := globalCondensedHomEquiv B A hμ hBμ hAμ
    rcases hA0.unique_from ((globalBoundedExtension B.hbound hμ hBμ).obj B.obj) with ⟨hu⟩
    let : Unique ((globalBoundedExtension B.hbound hμ hBμ).obj B.obj ⟶
        (globalBoundedExtension A.hbound hμ hAμ).obj A.obj) := hu
    have heq : B.toGlobal = Y := by
      change (CategoryTheory.Localization.Construction.objEquiv
        globalCondensedTransitions).toFun
        ((CategoryTheory.Localization.Construction.objEquiv
          globalCondensedTransitions).symm Y) = Y
      exact (CategoryTheory.Localization.Construction.objEquiv
        globalCondensedTransitions).apply_symm_apply Y
    let eY : (Y ⟶ A.toGlobal) ≃ (B.toGlobal ⟶ A.toGlobal) :=
      Equiv.cast (congrArg (fun Z ↦ Z ⟶ A.toGlobal) heq)
    exact ⟨(eY.trans e.symm).unique⟩

end Paper
