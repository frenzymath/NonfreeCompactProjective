import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Paper.CategoryTheory.AbelianSheafification
import Paper.CategoryTheory.BoundedSiteCocontinuous

/-!
# Comparison adjunction in the coefficient universe of the free objects

Source: Proposition 10.16, printed pp. 72--73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

/-- Restriction has a fully faithful left adjoint in the same coefficient
universe as `freeCondensedAbelian`.

Source: Proposition 10.16, pp. 72--73. Restriction preserves sheaves because
the finite covers and their overlaps are unchanged by the site inclusion.
Its left adjoint is left Kan extension followed by sheafification. The
full-faithful inclusion makes the Kan unit invertible. Cocontinuity, which
is the small-cover refinement lemma, carries the local bijectivity of the
sheafification unit to the smaller site. Thus the composite adjunction unit
is locally bijective, hence invertible between sheaves. The invertible-unit
criterion makes the left adjoint full and faithful. The displayed natural
isomorphism specifies all object and morphism data of restriction coherently.
-/
theorem boundedSite_largeComparisonAdjunction
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ') :
    ∃ (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
        Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1})
      (R : Sheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat.{u+1} ⥤
        Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
      (_adj : L ⊣ R)
      (_hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
        sheafToPresheaf (generatedTopology κ' hκ'.1.le) AddCommGrpCat ⋙
          (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
            (boundedSiteInclusion hκκ'.le).op),
      L.Full ∧ L.Faithful := by
  let j := boundedSiteInclusion hκκ'.le
  let J := generatedTopology κ hκ.1.le
  let K := generatedTopology κ' hκ'.1.le
  have hres (F : Sheaf K AddCommGrpCat.{u+1}) :
      Presheaf.IsSheaf J (j.op ⋙ F.obj) := by
    rw [addCommGrpSheaf_iff_forget]
    apply (finiteCoverTypeSheafCriterion.{u, u, u+1} hκ.1.le _).2
    intro I _ U Uᵢ q hq m hm
    exact (finiteCoverTypeSheafCriterion.{u, u, u+1} hκ'.1.le
      (F.obj ⋙ forget AddCommGrpCat)).1
      ((addCommGrpSheaf_iff_forget K F.obj).1 F.property)
      (j.obj U) (fun i ↦ j.obj (Uᵢ i)) (fun i ↦ j.map (q i))
      (isCoveringFamily_of_boundedSiteInclusion hκκ'.le Uᵢ q hq) m hm
  let R : Sheaf K AddCommGrpCat.{u+1} ⥤ Sheaf J AddCommGrpCat.{u+1} :=
    ObjectProperty.lift (Presheaf.IsSheaf J)
      (sheafToPresheaf K AddCommGrpCat ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj j.op) hres
  let L : Sheaf J AddCommGrpCat.{u+1} ⥤ Sheaf K AddCommGrpCat.{u+1} :=
    sheafToPresheaf J AddCommGrpCat.{u+1} ⋙
      (j.op.lan : (_ ⥤ AddCommGrpCat.{u+1}) ⥤ (_ ⥤ AddCommGrpCat.{u+1})) ⋙
      presheafToSheaf K AddCommGrpCat.{u+1}
  let adj : L ⊣ R := Adjunction.restrictFullyFaithful
    ((j.op.lanAdjunction AddCommGrpCat.{u+1}).comp
      (sheafificationAdjunction K AddCommGrpCat.{u+1}))
    (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{u+1})
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
  have : j.IsCocontinuous J K := boundedSiteInclusion_isCocontinuous hκ hκ' hκκ'
  have : j.Full := (boundedSiteInclusionFullyFaithful hκκ'.le).full
  have : j.Faithful := (boundedSiteInclusionFullyFaithful hκκ'.le).faithful
  have : IsIso (j.op.lanUnit (H := AddCommGrpCat.{u+1})) := inferInstance
  have hunit (F : Sheaf J AddCommGrpCat.{u+1}) : IsIso (adj.unit.app F) := by
    let α := (j.op.lanUnit (H := AddCommGrpCat.{u+1})).app F.obj
    let η := toSheafify K (j.op.lan.obj F.obj)
    have hαi : Presheaf.IsLocallyInjective J α := inferInstance
    have hαs : Presheaf.IsLocallySurjective J α := inferInstance
    have hηi : Presheaf.IsLocallyInjective J (Functor.whiskerLeft j.op η) :=
      Presheaf.isLocallyInjective_whisker J K j η
    have hηs : Presheaf.IsLocallySurjective J (Functor.whiskerLeft j.op η) :=
      Presheaf.isLocallySurjective_whisker J K j η
    apply (Sheaf.isLocallyBijective_iff_isIso _).mp
    constructor
    · change Presheaf.IsLocallyInjective J (α ≫ Functor.whiskerLeft j.op η)
      exact @Presheaf.isLocallyInjective_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hαi hηi
    · change Presheaf.IsLocallySurjective J (α ≫ Functor.whiskerLeft j.op η)
      exact @Presheaf.isLocallySurjective_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hαs hηs
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact ⟨L, R, adj, Iso.refl _, adj.fullyFaithfulLOfIsIsoUnit.full,
    adj.fullyFaithfulLOfIsIsoUnit.faithful⟩

end Paper
