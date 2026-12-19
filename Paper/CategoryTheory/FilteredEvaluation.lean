import Mathlib.CategoryTheory.Limits.Filtered
import Paper.CategoryTheory.FreeCondensed
import Paper.CategoryTheory.FilteredColimitFiniteRepresentatives
import Paper.CategoryTheory.FilteredColimitFiniteEqualities

/-!
# Filtered colimits on the bounded finite-cover site

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Proposition 10.9,
p. 69, compactness paragraph.

The site and its cardinal bound are exactly those of Definition 10.4.  Only
finite covering families enter the sheaf condition, so filtered colimits are
computed in the presheaf category and evaluation preserves them.  The independent
universe `v` for coefficient groups and small diagrams allows the auxiliary
coefficient universe of `freeCondensedAbelian` by taking `v = u+1`.  No bound on
the cardinalities of the coefficient groups, regularity of `κ`, or extremal
disconnectedness of a test space is assumed.
-/

universe u v

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

/-- The objectwise filtered colimit of bounded-site abelian sheaves is a sheaf.

Source: Proposition 10.9, proof, p. 69 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: apply `addCommGrpSheaf_iff_forget` and `finiteCoverTypeSheafCriterion`.
The forgetful functor on abelian groups preserves filtered colimits, and
presheaf colimits are evaluated objectwise.  For a finite jointly surjective
family `Uj → U`, its sheaf condition is the equalizer of the two maps from
the finite product of the values on `Uj` to the finite product of the values
on pairwise overlaps.  Filtered colimits of types commute with this finite
limit, by `colimitLimitIso`.  Concretely, lift the finitely many local sections
to a common diagram stage.  Lift their finitely many compatibility equalities
to a later common stage, and glue there using the sheaf condition of that
stage.  Its image in the colimit is the required global section.  If two global
sections have the same local restrictions, represent both at a common stage,
then make their finitely many local equalities hold at a later common stage.
Uniqueness of gluing there proves equality in the colimit.  For the empty
cover, filteredness supplies an object and the colimit of the zero values is
again zero.  This proves the finite-cover criterion, hence sheafhood, for the
same fixed topology and cardinal bound.
-/
theorem filteredColimitPresheaf_isSheaf
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{v}) :
    Presheaf.IsSheaf (generatedTopology κ hκ.1.le)
      (colimit (F ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le)
        AddCommGrpCat.{v})) := by
  classical
  let P := F ⋙ sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{v}
  let Q := colimit P
  let D (U : TestSpaceCategory κ) : J ⥤ Type v :=
    P ⋙ (evaluation _ AddCommGrpCat.{v}).obj (op U) ⋙ forget AddCommGrpCat
  let c (U : TestSpaceCategory κ) : Cocone (D U) :=
    (forget AddCommGrpCat).mapCocone
      (((evaluation _ AddCommGrpCat.{v}).obj (op U)).mapCocone (colimit.cocone P))
  have hc (U : TestSpaceCategory κ) : IsColimit (c U) :=
    isColimitOfPreserves (forget AddCommGrpCat)
      (isColimitOfPreserves ((evaluation _ AddCommGrpCat.{v}).obj (op U))
        (colimit.isColimit P))
  have hn {V W : TestSpaceCategory κ} (a : V ⟶ W) (j : J)
      (x : (P.obj j).obj (op W)) :
      (colimit.ι P j).app (op V) ((P.obj j).map a.op x) =
        Q.map a.op ((colimit.ι P j).app (op W) x) :=
    ConcreteCategory.congr_hom ((colimit.ι P j).naturality a.op) x
  have hf {j k : J} (f : j ⟶ k) {V W : TestSpaceCategory κ} (a : V ⟶ W)
      (x : (P.obj j).obj (op W)) :
      (F.map f).hom.app (op V) ((P.obj j).map a.op x) =
        (P.obj k).map a.op ((F.map f).hom.app (op W) x) :=
    ConcreteCategory.congr_hom ((F.map f).hom.naturality a.op) x
  have hw {j k : J} (f : j ⟶ k) (V : TestSpaceCategory κ)
      (x : (P.obj j).obj (op V)) :
      (colimit.ι P k).app (op V) ((F.map f).hom.app (op V) x) =
        (colimit.ι P j).app (op V) x :=
    ConcreteCategory.congr_hom (congr_app (colimit.w P f) (op V)) x
  change Presheaf.IsSheaf (generatedTopology κ hκ.1.le) Q
  rw [addCommGrpSheaf_iff_forget]
  apply (finiteCoverTypeSheafCriterion.{u, 0, v} hκ.1.le _).2
  intro I _ U Ui q hq m hm
  have hs (j : J) : Presieve.IsSheaf (generatedTopology κ hκ.1.le)
      ((P.obj j) ⋙ forget AddCommGrpCat) :=
    (addCommGrpSheaf_iff_forget _ _).1 (F.obj j).property
  have hcover (j : J) : Presieve.IsSheafFor
      ((P.obj j) ⋙ forget AddCommGrpCat) (Presieve.ofArrows Ui q) := by
    have h := hs j
    rw [generatedTopology, Presieve.isSheaf_coverage] at h
    exact h _ ⟨I, inferInstance, Ui, q, hq, rfl⟩
  obtain ⟨j, x, hx⟩ := filteredColimit_finite_representatives
    (fun i ↦ D (Ui i)) (fun i ↦ c (Ui i)) (fun i ↦ hc (Ui i)) m
  let V (p : I × I) := testSpaceOverlap hκ.1.le (q p.1) (q p.2)
  let a (p : I × I) := testSpaceOverlapFst hκ.1.le (q p.1) (q p.2)
  let b (p : I × I) := testSpaceOverlapSnd hκ.1.le (q p.1) (q p.2)
  have heq (p : I × I) :
      (c (V p)).ι.app j ((P.obj j).map (a p).op (x p.1)) =
        (c (V p)).ι.app j ((P.obj j).map (b p).op (x p.2)) := by
    change (colimit.ι P j).app (op (V p)) ((P.obj j).map (a p).op (x p.1)) =
      (colimit.ι P j).app (op (V p)) ((P.obj j).map (b p).op (x p.2))
    rw [hn, hn]
    change Q.map (a p).op ((c (Ui p.1)).ι.app j (x p.1)) =
      Q.map (b p).op ((c (Ui p.2)).ι.app j (x p.2))
    rw [hx p.1, hx p.2]
    exact hm p.1 p.2
  obtain ⟨k, f, he⟩ := filteredColimit_finite_equalities
    (fun p ↦ D (V p)) (fun p ↦ c (V p)) (fun p ↦ hc (V p))
    (fun p ↦ (P.obj j).map (a p).op (x p.1))
    (fun p ↦ (P.obj j).map (b p).op (x p.2)) heq
  let y (i : I) := (F.map f).hom.app (op (Ui i)) (x i)
  have hy (i l : I) :
      (P.obj k).map (testSpaceOverlapFst hκ.1.le (q i) (q l)).op (y i) =
        (P.obj k).map (testSpaceOverlapSnd hκ.1.le (q i) (q l)).op (y l) := by
    change (P.obj k).map (a (i, l)).op (y i) =
      (P.obj k).map (b (i, l)).op (y l)
    dsimp only [y]
    rw [← hf f, ← hf f]
    exact he (i, l)
  obtain ⟨s, hglue, _⟩ :=
    ((finiteCoverTypeSheafCriterion hκ.1.le _).1 (hs k)) U Ui q hq y hy
  change ∀ i, (P.obj k).map (q i).op s = y i at hglue
  let s' := (colimit.ι P k).app (op U) s
  have hglue' (i : I) : Q.map (q i).op s' = m i := by
    dsimp only [s']
    rw [← hn, hglue i]
    exact (hw f (Ui i) (x i)).trans (hx i)
  refine ⟨s', hglue', ?_⟩
  intro t ht
  change ∀ i, Q.map (q i).op t = m i at ht
  obtain ⟨l, xt, xs, hxt, hxs⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂ (hc U) t s'
  have hlocal (i : I) :
      (c (Ui i)).ι.app l ((P.obj l).map (q i).op xt) =
        (c (Ui i)).ι.app l ((P.obj l).map (q i).op xs) := by
    change (colimit.ι P l).app (op (Ui i)) ((P.obj l).map (q i).op xt) =
      (colimit.ι P l).app (op (Ui i)) ((P.obj l).map (q i).op xs)
    rw [hn, hn]
    change Q.map (q i).op ((c U).ι.app l xt) = Q.map (q i).op ((c U).ι.app l xs)
    rw [hxt, hxs, ht i, hglue' i]
  obtain ⟨r, g, hg⟩ := filteredColimit_finite_equalities
    (fun i ↦ D (Ui i)) (fun i ↦ c (Ui i)) (fun i ↦ hc (Ui i))
    (fun i ↦ (P.obj l).map (q i).op xt)
    (fun i ↦ (P.obj l).map (q i).op xs) hlocal
  have hsep : (F.map g).hom.app (op U) xt = (F.map g).hom.app (op U) xs := by
    apply (hcover r).isSeparatedFor.ext
    intro W a ha
    rcases ha with ⟨i⟩
    change (P.obj r).map (q i).op ((F.map g).hom.app (op U) xt) =
      (P.obj r).map (q i).op ((F.map g).hom.app (op U) xs)
    rw [← hf g, ← hf g]
    exact hg i
  calc
    t = (colimit.ι P l).app (op U) xt := hxt.symm
    _ = (colimit.ι P r).app (op U) ((F.map g).hom.app (op U) xt) := (hw g U xt).symm
    _ = (colimit.ι P r).app (op U) ((F.map g).hom.app (op U) xs) := congrArg _ hsep
    _ = (colimit.ι P l).app (op U) xs := hw g U xs
    _ = s' := hxs

/-- The inclusion of bounded-site sheaves creates every filtered colimit.

Source: Proposition 10.9, proof, p. 69.  The objectwise presheaf colimit is a
sheaf by `filteredColimitPresheaf_isSheaf`.  Since sheaves form a full
subcategory, its presheaf colimit cocone is also universal among sheaves.
-/
@[instance_reducible]
noncomputable def sheafToPresheaf_createsFilteredColimits
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (J : Type v) [SmallCategory J] [IsFiltered J] :
    CreatesColimitsOfShape J
      (sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{v}) := by
  exact ⟨fun {F} ↦ createsColimitFullSubcategoryInclusion F
    (filteredColimitPresheaf_isSheaf hκ F)⟩

/-- The bounded-site sheaf category has the filtered colimits computed above.

Source: Proposition 10.9, proof, p. 69.  Abelian presheaves have objectwise
colimits of the indicated size, and the inclusion creates the filtered ones.
-/
theorem boundedSheaf_hasFilteredColimits
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) :
    HasFilteredColimitsOfSize.{v, v}
      (Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{v}) := by
  constructor
  intro J _ _
  let := sheafToPresheaf_createsFilteredColimits.{u, v} hκ J
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{v})

/-- The inclusion of bounded-site sheaves preserves filtered colimits.

Source: Proposition 10.9, proof, p. 69.  A functor creating these colimits
preserves them; creation is supplied by `sheafToPresheaf_createsFilteredColimits`.
-/
theorem sheafToPresheaf_preservesFilteredColimits
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) :
    PreservesFilteredColimitsOfSize.{v, v}
      (sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{v}) := by
  constructor
  intro J _ _
  let := sheafToPresheaf_createsFilteredColimits.{u, v} hκ J
  infer_instance

/-- Underlying-set evaluation at any bounded test space preserves filtered colimits.

Source: Proposition 10.9, proof, p. 69.  Compose preservation by the inclusion
into presheaves with objectwise evaluation and preservation of filtered colimits
by the forgetful functor from abelian groups.  Equivalently, the canonical map
`colim_j M_j(X) → (colim_j M_j)(X)` is a bijection.  This includes the empty test
space and does not require that `X` be extremally disconnected.
-/
theorem sheafEvaluation_preservesFilteredColimits
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ) (X : TestSpaceCategory κ) :
    PreservesFilteredColimitsOfSize.{v, v}
      (sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{v} ⋙
        (evaluation (TestSpaceCategory κ)ᵒᵖ AddCommGrpCat.{v}).obj (op X) ⋙
        forget AddCommGrpCat.{v}) := by
  let := sheafToPresheaf_preservesFilteredColimits.{u, v} hκ
  constructor
  intro J _ _
  infer_instance

end Paper
