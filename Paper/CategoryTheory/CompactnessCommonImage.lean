import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Compactness for cocones contained in a fully faithful image

Source: the compactness comparison in §10.5, p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`. This is its general categorical
step: a given colimit, including its vertex, can be lifted to a fully faithful
image, where finite presentability gives factorization and eventual equality.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

noncomputable section

/-- For a filtered cocone in a fully faithful image, bounded compactness gives
compactness of its image whenever the image cocone is a colimit.
Source: §10.5, p. 73. Proof: reflect the colimit, lift maps by fullness, apply
bounded factorization and eventual equality, and map the resulting witnesses. -/
theorem isColimit_coyoneda_mapCocone_of_fullyFaithful
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (P : C) [IsFinitelyPresentable.{w} P]
    {J : Type w} [SmallCategory J] [IsFiltered J] {K : J ⥤ C} {c : Cocone K}
    (hc : IsColimit (F.mapCocone c)) :
    Nonempty (IsColimit ((coyoneda.obj (op (F.obj P))).mapCocone (F.mapCocone c))) := by
  have hc' := isColimitOfReflects F hc
  refine ⟨Types.FilteredColimit.isColimitOf _ _ ?_ ?_⟩
  · intro f
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc' (F.preimage f)
    refine ⟨j, F.map p, ?_⟩
    change f = F.map p ≫ F.map (c.ι.app j)
    rw [← F.map_comp, hp, F.map_preimage]
  · intro i j f g hfg
    have heq : F.preimage f ≫ c.ι.app i = F.preimage g ≫ c.ι.app j :=
      F.map_injective (by simpa using hfg)
    obtain ⟨k, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc'
      (F.preimage f) (F.preimage g) heq
    refine ⟨k, a, b, ?_⟩
    simpa using congrArg F.map hab

/-- A filtered colimit whose diagram and vertex lie in a fully faithful image
satisfies the compactness comparison for the image of any compact object.
Source: §10.5, p. 73. Proof: lift the diagram through the essential image,
lift its colimit vertex by the fully faithful creation criterion, and apply
the preceding factorization and equality argument. Transport the resulting
colimit of hom-sets along the two specified cocone isomorphisms. -/
theorem isColimit_coyoneda_of_essImage
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (P : C) [IsFinitelyPresentable.{w} P]
    {J : Type w} [SmallCategory J] [IsFiltered J] {K : J ⥤ D} {c : Cocone K}
    (hc : IsColimit c) (hK : ∀ j, F.essImage (K.obj j)) (hpt : F.essImage c.pt) :
    Nonempty (IsColimit ((coyoneda.obj (op (F.obj P))).mapCocone c)) := by
  let K' := Functor.essImage.liftFunctor K F hK
  let e : K' ⋙ F ≅ K := Functor.essImage.liftFunctorCompIso K F hK
  let c' := (Cocone.precompose e.hom).obj c
  have hc' : IsColimit c' := (IsColimit.precomposeHomEquiv e c).symm hc
  obtain ⟨X, ⟨iX⟩⟩ := hpt
  let : CreatesColimit K' F := createsColimitOfFullyFaithfulOfIso' hc' X iX
  let c₀ : Cocone K' := liftColimit hc'
  let i₀ : F.mapCocone c₀ ≅ c' := liftedColimitMapsToOriginal hc'
  have hc₀ : IsColimit (F.mapCocone c₀) := hc'.ofIsoColimit i₀.symm
  let H := coyoneda.obj (op (F.obj P))
  obtain ⟨hH⟩ := isColimit_coyoneda_mapCocone_of_fullyFaithful F P hc₀
  have hH' : IsColimit (H.mapCocone c') :=
    hH.ofIsoColimit ((Cocone.functoriality _ H).mapIso i₀)
  have hH'' : IsColimit ((Cocone.precompose (Functor.whiskerRight e.hom H)).obj
      (H.mapCocone c)) :=
    hH'.ofIsoColimit (Functor.mapCoconePrecompose H)
  exact ⟨IsColimit.precomposeHomEquiv (Functor.isoWhiskerRight e H) (H.mapCocone c) hH''⟩

end
end Paper
