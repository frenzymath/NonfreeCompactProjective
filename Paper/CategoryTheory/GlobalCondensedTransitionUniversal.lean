import Paper.CategoryTheory.GlobalCondensedPresentation

/-!
# Universal properties of bounded extension units

Source: Proposition 10.16 and Section 10.5, printed pp. 72--73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
A transition unit is universal for maps to representatives above its target bound.
Full faithfulness also makes postcomposition bijective for sources below its source bound.
-/

open CategoryTheory Opposite
universe u
namespace Paper
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BoundedCondensedRepresentative

/-- The inclusion at an equal bound is the identity on the site. -/
lemma siteInclusion_id (κ : Cardinal.{u}) :
    boundedSiteInclusion (le_rfl : κ ≤ κ) = 𝟭 (TestSpaceCategory κ) := by
  refine CategoryTheory.Functor.ext (fun X ↦ rfl) ?_
  intros X Y f
  cases X
  cases Y
  cases f using InducedCategory.Hom.rec
  rfl

/-- Actual restriction to any smaller or equal strong-limit bound is a sheaf.
For a strict inequality, transport the chosen right adjoint's sheaf property
through its specified presheaf isomorphism; equality gives the original sheaf. -/
lemma restriction_isSheaf (C : BoundedCondensedRepresentative.{u})
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) (h : κ ≤ C.bound) :
    Presheaf.IsSheaf (generatedTopology κ hκ.1.le)
      ((boundedSiteInclusion h).op ⋙ C.obj.obj) := by
  rcases h.eq_or_lt with heq | hlt
  · subst κ
    rw [siteInclusion_id]
    simpa [CategoryTheory.Functor.op, CategoryTheory.Functor.comp] using C.obj.property
  · exact (Presheaf.isSheaf_of_iso_iff
      ((globalBoundedRestrictionIso hκ C.hbound hlt).app C.obj)).1
        ((globalBoundedRestriction hκ C.hbound hlt).obj C.obj).property

/-- A representative restricted literally on test spaces to a smaller or equal bound. -/
def restrict (C : BoundedCondensedRepresentative.{u}) {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (h : κ ≤ C.bound) :
    GlobalBoundedAbelianGroups κ hκ :=
  ⟨(boundedSiteInclusion h).op ⋙ C.obj.obj, restriction_isSheaf C hκ h⟩

/-- Raw arrows are exactly sheaf morphisms into actual restriction. -/
def homRestrictEquiv (A C : BoundedCondensedRepresentative.{u}) (h : A.bound ≤ C.bound) :
    (A ⟶ C) ≃ (A.obj ⟶ C.restrict A.hbound h) where
  toFun f := ⟨f.hom⟩
  invFun f := ⟨h, f.hom⟩
  left_inv f := by cases f using Hom.rec; rfl
  right_inv f := rfl

/-- Precomposition with an extension unit is bijective for any target whose
bound is at least the extension bound. Apply the extension adjunction to actual
restriction of the target; the restriction comparison and its naturality identify
the resulting equivalence with precomposition by the specified unit. -/
lemma transition_precomp_bijective (A C : BoundedCondensedRepresentative.{u})
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) (hA : A.bound < κ)
    (hC : κ ≤ C.bound) :
    Function.Bijective (fun f : A.extend hκ hA ⟶ C ↦ A.transition hκ hA ≫ f) := by
  let R := C.restrict hκ hC
  let adj := globalBoundedExtensionAdjunction A.hbound hκ hA
  let i := globalBoundedRestrictionIso A.hbound hκ hA
  let e : (A.extend hκ hA ⟶ C) ≃
      (A.obj ⟶ (globalBoundedRestriction A.hbound hκ hA).obj R) :=
    (homRestrictEquiv (A.extend hκ hA) C hC).trans (adj.homEquiv A.obj R)
  let j : (globalBoundedRestriction A.hbound hκ hA).obj R ≅
      C.restrict A.hbound (hA.le.trans hC) :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (i.app R ≪≫ eqToIso (by
        change (boundedSiteInclusion hA.le).op ⋙
            ((boundedSiteInclusion hC).op ⋙ C.obj.obj) = _
        refine CategoryTheory.Functor.ext (fun U ↦ rfl) ?_
        intros
        rfl))
  let e' : (A.extend hκ hA ⟶ C) ≃ (A ⟶ C) :=
    e.trans ((Iso.homCongr (Iso.refl A.obj) j).trans
      (homRestrictEquiv A C (hA.le.trans hC)).symm)
  have he : (fun f : A.extend hκ hA ⟶ C ↦ A.transition hκ hA ≫ f) = e' := by
    funext f
    apply Hom.ext
    intro U
    have hn := congrArg (fun z ↦ z.app U) (i.hom.naturality
      ((homRestrictEquiv (A.extend hκ hA) C hC) f))
    change ((globalBoundedExtensionUnit A.hbound hκ hA).app A.obj).app U ≫
      f.hom.app ((boundedSiteInclusion hA.le).op.obj U) = _
    change _ = (((adj.homEquiv A.obj R) ⟨f.hom⟩).hom ≫ j.hom.hom).app U
    rw [adj.homEquiv_unit]
    change _ = (((adj.unit.app A.obj) ≫
      (globalBoundedRestriction A.hbound hκ hA).map
        (⟨f.hom⟩ : (A.extend hκ hA).obj ⟶ R)).hom ≫ j.hom.hom).app U
    have hj : j.hom.hom.app U = (i.hom.app R).app U := by
      simp [j, Functor.FullyFaithful.preimageIso]
    simp only [NatTrans.comp_app] at *
    rw [hj]
    change (((adj.unit.app A.obj).hom.app U ≫
      (i.hom.app ((globalBoundedExtension A.hbound hκ hA).obj A.obj)).app U) ≫
      f.hom.app ((boundedSiteInclusion hA.le).op.obj U)) = _
    change ((globalBoundedRestriction A.hbound hκ hA).map
        (⟨f.hom⟩ : (A.extend hκ hA).obj ⟶ R)).hom.app U ≫
        (i.hom.app R).app U =
      (i.hom.app ((globalBoundedExtension A.hbound hκ hA).obj A.obj)).app U ≫
        f.hom.app ((boundedSiteInclusion hA.le).op.obj U) at hn
    change _ = ((adj.unit.app A.obj).hom.app U ≫
      ((globalBoundedRestriction A.hbound hκ hA).map
        (⟨f.hom⟩ : (A.extend hκ hA).obj ⟶ R)).hom.app U) ≫ (i.hom.app R).app U
    simpa only [Category.assoc] using
      congrArg (fun z ↦ (adj.unit.app A.obj).hom.app U ≫ z) hn.symm
  rw [he]
  exact e'.bijective

/-- The presheaf unit is invertible because the extension left adjoint is full
and faithful and the chosen restriction comparison is an isomorphism. -/
instance transition_unit_isIso (A : BoundedCondensedRepresentative.{u})
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) (hA : A.bound < κ) :
    IsIso ((globalBoundedExtensionUnit A.hbound hκ hA).app A.obj) := by
  dsimp [globalBoundedExtensionUnit]
  infer_instance

/-- Postcomposition with an extension unit is bijective for any source below
its original bound. Its inverse is composition with the restricted inverse of
the presheaf unit. -/
lemma transition_postcomp_bijective (A C : BoundedCondensedRepresentative.{u})
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) (hA : A.bound < κ)
    (hC : C.bound ≤ A.bound) :
    Function.Bijective (fun f : C ⟶ A ↦ f ≫ A.transition hκ hA) := by
  let t := (globalBoundedExtensionUnit A.hbound hκ hA).app A.obj
  let e : (C ⟶ A) ≃ (C ⟶ A.extend hκ hA) :=
    { toFun := fun f ↦ f ≫ A.transition hκ hA
      invFun := fun f ↦
        { le := hC
          hom := f.hom ≫ Functor.whiskerLeft (boundedSiteInclusion hC).op (inv t) }
      left_inv := by
        intro f
        apply Hom.ext
        intro U
        change (f.hom.app U ≫ t.app ((boundedSiteInclusion hC).op.obj U)) ≫
          (inv t).app ((boundedSiteInclusion hC).op.obj U) = f.hom.app U
        simp
      right_inv := by
        intro f
        apply Hom.ext
        intro U
        change (f.hom.app U ≫ (inv t).app ((boundedSiteInclusion hC).op.obj U)) ≫
          t.app ((boundedSiteInclusion hC).op.obj U) = f.hom.app U
        simp }
  exact e.bijective
/-- A fixed bounded sheaf category embeds fully faithfully among raw representatives.
Both inverse maps retain the components of the same natural transformation. -/
def inclusionFullyFaithful (κ : Cardinal.{u})
    (hκ : IsUncountableStrongLimit κ) : (inclusion κ hκ).FullyFaithful where
  preimage f := ⟨{ app := fun U ↦ f.hom.app U
                   naturality := fun _ _ k ↦ f.hom.naturality k }⟩
  map_preimage f := by apply Hom.ext; intro U; rfl
  preimage_map f := rfl

end BoundedCondensedRepresentative
end
end Paper
