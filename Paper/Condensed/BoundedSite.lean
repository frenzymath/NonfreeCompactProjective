import Mathlib
import Paper.CategoryTheory.BoundedSiteLargeAdjunction

/-!
# From a bounded test site to all compact Hausdorff spaces

The proof of Proposition 10.16 (pp. 72–73) applies to the inclusion into
Mathlib's entire coherent CompHaus site. Finite covers restrict to the bounded
site, and every cover of a bounded object has a bounded refinement by the
small-range factorization. Left Kan extension followed by sheafification is
therefore fully faithful: its adjunction unit is locally bijective, hence invertible.
-/

universe u w

open CategoryTheory Limits Opposite

namespace Paper

/-- The full inclusion of the cardinal-bounded test spaces into CompHaus. -/
abbrev boundedCompHaus (κ : Cardinal.{u}) : TestSpaceCategory κ ⥤ CompHaus.{u} :=
  (BoundedTestSpace κ).ι

/-- Finite-cover descent on CompHaus, stated using the actual pullback spaces. -/
theorem compHausFiniteSheafCriterion (P : CompHaus.{u}ᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (coherentTopology CompHaus) P ↔
      ∀ (U : CompHaus.{u}) (I : Type) [Fintype I] (V : I → CompHaus.{u})
        (q : ∀ i, V i ⟶ U), (∀ x : U, ∃ i y, q i y = x) →
        ∀ (m : ∀ i, P.obj (op (V i))),
          (∀ i k, P.map (CompHausLike.pullback.fst (q i) (q k)).op (m i) =
            P.map (CompHausLike.pullback.snd (q i) (q k)).op (m k)) →
          ∃! s : P.obj (op U), ∀ i, P.map (q i).op s = m i := by
  classical
  rw [isSheaf_coherent]
  constructor
  · intro h U I _ V q hq m hm
    have hc := h U I V q (CompHaus.effectiveEpiFamily_of_jointly_surjective V q hq)
    apply (Presieve.isSheafFor_arrows_iff P q).mp hc m
    intro i k Z a b hab
    let l := CompHausLike.pullback.lift (q i) (q k) a b hab
    have ht := congrArg (P.map l.op) (hm i k)
    change P.map a.op (m i) = P.map b.op (m k)
    simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, l,
      CompHausLike.pullback.lift_fst, CompHausLike.pullback.lift_snd] using ht
  · intro h U I _ V q hq
    let := Fintype.ofFinite I
    rw [Presieve.isSheafFor_arrows_iff]
    intro m hm
    apply h U I V q (((CompHaus.effectiveEpiFamily_tfae V q).out 1 3).mp hq) m
    intro i k
    exact hm i k (CompHausLike.pullback (q i) (q k))
      (CompHausLike.pullback.fst (q i) (q k))
      (CompHausLike.pullback.snd (q i) (q k)) (CompHausLike.pullback.condition _ _)

/-- Restricting a coherent abelian sheaf gives a sheaf for the bounded topology. -/
theorem boundedCompHaus_restrict_isSheaf {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (F : Sheaf (coherentTopology CompHaus.{u}) AddCommGrpCat.{u+1}) :
    Presheaf.IsSheaf (generatedTopology κ hκ.1.le) ((boundedCompHaus κ).op ⋙ F.obj) := by
  rw [addCommGrpSheaf_iff_forget]
  apply (finiteCoverTypeSheafCriterion.{u, 0, u+1} hκ.1.le _).mpr
  intro I _ U V q hq m hm
  exact (compHausFiniteSheafCriterion (F.obj ⋙ forget AddCommGrpCat)).mp
    ((addCommGrpSheaf_iff_forget _ _).mp F.property)
    U.obj I (fun i ↦ (V i).obj) (fun i ↦ (q i).hom) hq m hm

/-- Every coherent cover of a bounded space has a bounded finite refinement. -/
theorem boundedCompHaus_isCocontinuous {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) :
    (boundedCompHaus κ).IsCocontinuous
      (generatedTopology κ hκ.1.le) (coherentTopology CompHaus) := by
  classical
  constructor
  intro U S hS
  obtain ⟨I, hI, Y, q, hq, hm⟩ :=
    (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily S).mp hS
  let := Fintype.ofFinite I
  have hs := ((CompHaus.effectiveEpiFamily_tfae Y q).out 1 3).mp hq
  choose V g hg using fun i ↦ exists_small_range_factor hκ.2 U.property (q i)
  let p : ∀ i, V i ⟶ U := fun i ↦ ObjectProperty.homMk (g i ≫ q i)
  apply (coveringCoverage κ hκ.1.le).mem_toGrothendieck_sieves_of_superset
    (R := Presieve.ofArrows V p)
  · intro W f hf
    rcases hf with ⟨i⟩
    exact S.downward_closed (hm i) (g i)
  · refine ⟨I, inferInstance, V, p, ?_, rfl⟩
    intro x
    obtain ⟨i, y, hy⟩ := hs x
    obtain ⟨z, hz⟩ := hg i ⟨y, hy⟩
    exact ⟨i, z, hz⟩
noncomputable section

/-- Actual restriction has a fully faithful left adjoint. The proof constructs
an invertible unit using cocontinuity and local bijectivity of sheafification. -/
theorem boundedCompHaus_largeComparisonAdjunction
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) :
    ∃ (L : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⥤
        Sheaf (coherentTopology CompHaus) AddCommGrpCat.{u+1})
      (R : Sheaf (coherentTopology CompHaus) AddCommGrpCat.{u+1} ⥤
        Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
      (_adj : L ⊣ R)
      (_hR : R ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat ≅
        sheafToPresheaf (coherentTopology CompHaus) AddCommGrpCat ⋙
          (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
            (boundedCompHaus κ).op),
      L.Full ∧ L.Faithful := by
  let j := boundedCompHaus κ
  let J := generatedTopology κ hκ.1.le
  let K := coherentTopology CompHaus
  have hres (F : Sheaf K AddCommGrpCat.{u+1}) :
      Presheaf.IsSheaf J (j.op ⋙ F.obj) := boundedCompHaus_restrict_isSheaf hκ F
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
  have : j.IsCocontinuous J K := boundedCompHaus_isCocontinuous hκ
  have : j.Full := inferInstanceAs ((BoundedTestSpace κ).ι.Full)
  have : j.Faithful := inferInstanceAs ((BoundedTestSpace κ).ι.Faithful)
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

end
end Paper
