import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Sites.Limits
import Paper.CategoryTheory.SitePair
import Paper.CategoryTheory.DisjointCoverSections
import Paper.CategoryTheory.FreeEvaluation

/-!
# Free condensed abelian groups on finite disjoint unions

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 10.2--10.4,
printed pp. 66--67, especially the finite-disjoint-union formula following
Definition 10.4.

We reuse the explicit compact Hausdorff disjoint union and its strict cardinal
bound from `Paper.CategoryTheory.SitePair`. The comparison map is induced by
the actual summand inclusions. The index type and all summands may be empty.
An arbitrary finite index type is reindexed by a lifted finite ordinal, so the
constructed test space stays in the universe of the original bound.
The coefficient universe is the auxiliary lift already used by `freeCondensedAbelian`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits

namespace Paper

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- A finite index type can be represented in the universe of the bounded test spaces.

Source: the finite-family convention in Definitions 10.2--10.4, pp. 66--67.
This is the ordinary equivalence with a finite ordinal, with a universe lift.
-/
noncomputable def finiteCoproductIndexEquiv (J : Type v) [Fintype J] :
    ULift.{u} (Fin (Fintype.card J)) ≃ J :=
  Equiv.ulift.trans (Fintype.equivFin J).symm

/-- The finite disjoint union, regarded as an object of the original bounded site.

Source: the finite-union construction used in Definitions 10.2--10.4, pp. 66--67.
Its underlying space and cardinality proof are the existing constructions from `SitePair`.
The finite index equivalence only relabels the summands; it adds no points or hypotheses.
-/
noncomputable def testSpaceFiniteCoproduct
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] (Y : J → TestSpaceCategory κ) : TestSpaceCategory κ :=
  let Z := Y ∘ finiteCoproductIndexEquiv.{u, v} J
  ⟨boundedFiniteDisjointUnion Z, bounded_finite_disjoint_union_bounded hκ Z⟩

/-- The continuous inclusion of a summand into the bounded finite disjoint union.

Source: the summand cover in Definition 10.2 and the formula after Definition 10.4,
pp. 66--67. This is Mathlib's inclusion into the explicit topological sigma type.
-/
noncomputable def testSpaceFiniteCoproductι
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] (Y : J → TestSpaceCategory κ) (j : J) :
    Y j ⟶ testSpaceFiniteCoproduct hκ Y := by
  let e := finiteCoproductIndexEquiv.{u, v} J
  exact eqToHom (congrArg Y (e.apply_symm_apply j).symm) ≫
    ObjectProperty.homMk (CompHausLike.finiteCoproduct.ι (fun i ↦ (Y (e i)).obj) (e.symm j))

/-- The canonical map from the finite biproduct to the free object on the disjoint union.

Source: the direct-sum formula following Definition 10.4, p. 67. Its component at `j`
is exactly `Z[ι_j]`, where `ι_j` is the continuous summand inclusion.
-/
noncomputable def freeCondensedFiniteCoproductComparison
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] (Y : J → TestSpaceCategory κ) :
    (⨁ fun j ↦ freeCondensedAbelian hκ (Y j)) ⟶
      freeCondensedAbelian hκ (testSpaceFiniteCoproduct hκ Y) :=
  biproduct.desc (fun j ↦ freeCondensedMap hκ (testSpaceFiniteCoproductι hκ Y j))

/-- The bounded free-object functor sends every finite disjoint union to a biproduct.

Source: Definitions 10.2--10.4, pp. 66--67, and the finite-disjoint-union formula
following Definition 10.4 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The reused cardinality bound makes the topological sigma type a test space
at the same `κ`, including for an empty index type. For any abelian sheaf `M`, a map
from the raw free presheaf on `W` to `M` is determined by the image `m` of `[id_W]`:
naturality sends `[f : V ⟶ W]` to `M.map f.op m`, and additive extension gives the
unique such map for every `m`. Sheafification therefore gives a natural bijection
`Hom(Z[W], M) ≃ M(W)`. Apply the sheaf condition to the summand inclusions into the
finite disjoint union. Distinct summands have empty overlap and the empty cover
forces `M(∅) = 0`; self-overlap compatibility is automatic. Thus every tuple of
sections on the summands glues uniquely, giving `M(⨿ j, Y j) ≃ ∏ j, M(Y j)`.
Under the preceding Hom bijections restriction is precomposition with `Z[ι_j]`.
These maps consequently exhibit the free object on the union as a coproduct.
The finite biproduct is also a coproduct of the same family, and its unique
comparison map respecting the inclusions is exactly the displayed map. The
comparison in the reverse direction has identity composites by coproduct
uniqueness, so this map is an isomorphism. For the empty family the same argument
identifies its Hom sets with the singleton empty product, so the result includes
the zero object. Empty summands require no choice of a point, and no regularity
assumption on `κ` is used.
-/
theorem freeCondensedFiniteCoproduct_isIso
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] (Y : J → TestSpaceCategory κ) :
    IsIso (freeCondensedFiniteCoproductComparison hκ Y) := by
  classical
  let e := finiteCoproductIndexEquiv.{u, v} J
  let E := (Equiv.sigmaCongrLeft (β := fun j ↦ (Y j).obj) e).symm
  have hE (j : J) (x : (Y j).obj) :
      (testSpaceFiniteCoproductι hκ Y j).hom x = E ⟨j, x⟩ := by
    have heq {A B : TestSpaceCategory κ} (h : A = B) (a : A.obj) :
        HEq ((eqToHom h).hom a) a := by
      cases h
      rfl
    dsimp only [testSpaceFiniteCoproductι, E]
    change (⟨e.symm j, _⟩ : Σ i, (Y (e i)).obj) = ⟨e.symm j, _⟩
    exact Sigma.ext_iff.mpr ⟨rfl, (heq _ x).trans
      (eqRec_heq (φ := fun j ↦ (Y j).obj) (e.apply_symm_apply j).symm x).symm⟩
  have hcover : IsCoveringFamily (testSpaceFiniteCoproduct hκ Y) Y
      (testSpaceFiniteCoproductι hκ Y) := by
    intro z
    obtain ⟨⟨j, x⟩, hx⟩ := E.surjective z
    exact ⟨j, x, (hE j x).trans hx⟩
  have hinj (j : J) : Function.Injective (testSpaceFiniteCoproductι hκ Y j).hom := by
    intro x y hxy
    rw [hE, hE] at hxy
    exact eq_of_heq (Sigma.ext_iff.mp (E.injective hxy)).2
  have hdisj (j k : J) (x : (Y j).obj) (y : (Y k).obj)
      (hxy : (testSpaceFiniteCoproductι hκ Y j).hom x =
        (testSpaceFiniteCoproductι hκ Y k).hom y) : j = k := by
    rw [hE, hE] at hxy
    exact congrArg Sigma.fst (E.injective hxy)
  apply isIso_of_coyoneda_map_bijective
  intro M
  let ev (X : TestSpaceCategory κ) :=
    freeCondensedHomEquiv hκ X M
  let evs := Equiv.piCongrRight (fun j ↦ ev (Y j))
  have hrestrict := disjointCoverSections_bijective hκ.1.le
    (M.obj ⋙ forget AddCommGrpCat)
    ((addCommGrpSheaf_iff_forget _ _).1 M.property)
    (testSpaceFiniteCoproduct hκ Y) Y (testSpaceFiniteCoproductι hκ Y)
    hcover hinj hdisj
  have hpre : Function.Bijective
      (fun g : freeCondensedAbelian hκ (testSpaceFiniteCoproduct hκ Y) ⟶ M ↦
        fun j ↦ freeCondensedMap hκ (testSpaceFiniteCoproductι hκ Y j) ≫ g) := by
    apply Function.Bijective.of_comp_left (f := evs) ?_ evs.injective
    have heq : (fun g : freeCondensedAbelian hκ (testSpaceFiniteCoproduct hκ Y) ⟶ M ↦
        evs (fun j ↦ freeCondensedMap hκ (testSpaceFiniteCoproductι hκ Y j) ≫ g)) =
        (fun s ↦ fun j ↦ M.obj.map (testSpaceFiniteCoproductι hκ Y j).op s) ∘
          ev (testSpaceFiniteCoproduct hκ Y) := by
      funext g j
      exact freeCondensedHomEquiv_naturality_left hκ
        (testSpaceFiniteCoproductι hκ Y j) M g
    change Function.Bijective (fun g ↦ evs
      (fun j ↦ freeCondensedMap hκ (testSpaceFiniteCoproductι hκ Y j) ≫ g))
    rw [heq]
    exact hrestrict.comp (ev (testSpaceFiniteCoproduct hκ Y)).bijective
  constructor
  · intro g h hgh
    apply hpre.injective
    funext j
    have hj := congrArg
      (fun f ↦ biproduct.ι (fun j ↦ freeCondensedAbelian hκ (Y j)) j ≫ f) hgh
    simpa only [freeCondensedFiniteCoproductComparison, biproduct.ι_desc_assoc] using hj
  · intro g
    obtain ⟨h, hh⟩ := hpre.surjective
      (fun j ↦ biproduct.ι (fun j ↦ freeCondensedAbelian hκ (Y j)) j ≫ g)
    refine ⟨h, biproduct.hom_ext' _ _ (fun j ↦ ?_)⟩
    simpa only [freeCondensedFiniteCoproductComparison, biproduct.ι_desc_assoc]
      using congrFun hh j

/-- The canonical finite-disjoint-union isomorphism from Definition 10.4, p. 67.

Its data come from the explicitly defined comparison map and its named isomorphism theorem.
-/
noncomputable def freeCondensedFiniteCoproductIso
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] (Y : J → TestSpaceCategory κ) :
    (⨁ fun j ↦ freeCondensedAbelian hκ (Y j)) ≅
      freeCondensedAbelian hκ (testSpaceFiniteCoproduct hκ Y) := by
  letI := freeCondensedFiniteCoproduct_isIso hκ Y
  exact asIso (freeCondensedFiniteCoproductComparison hκ Y)

/-- The isomorphism respects the specified summand inclusions.

Source: the canonical direct-sum formula following Definition 10.4, p. 67.
Proof: the comparison map is `biproduct.desc` of the induced inclusion maps.
-/
@[reassoc (attr := simp)]
theorem freeCondensedFiniteCoproductIso_ι
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] (Y : J → TestSpaceCategory κ) (j : J) :
    biproduct.ι (fun j ↦ freeCondensedAbelian hκ (Y j)) j ≫
        (freeCondensedFiniteCoproductIso hκ Y).hom =
      freeCondensedMap hκ (testSpaceFiniteCoproductι hκ Y j) :=
  biproduct.ι_desc _ _

/-- The induced summand maps exhibit the free object on the union as a coproduct.

Source: Definitions 10.2--10.4, pp. 66--67.
Proof: the comparison from the biproduct colimit is an isomorphism by the main theorem;
transport its colimit property across this comparison.
-/
theorem freeCondensedFiniteCoproduct_isColimit
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] (Y : J → TestSpaceCategory κ) :
    Nonempty (IsColimit
      (Cofan.mk (freeCondensedAbelian hκ (testSpaceFiniteCoproduct hκ Y))
        (fun j ↦ freeCondensedMap hκ (testSpaceFiniteCoproductι hκ Y j)))) := by
  let hc := biproduct.isColimit (fun j ↦ freeCondensedAbelian hκ (Y j))
  exact hc.nonempty_isColimit_iff_isIso_desc.mpr (freeCondensedFiniteCoproduct_isIso hκ Y)

/-- The empty-family case gives the zero object, including empty summands.

Source: the empty-cover consequence in Definition 10.2, p. 66, together with
Definition 10.4, p. 67. Proof: an empty biproduct has identity equal to zero by
biproduct extensionality, so it is a zero object. Transport across the comparison isomorphism.
-/
theorem freeCondensedFiniteCoproduct_isZero_of_isEmpty
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type v} [Fintype J] [IsEmpty J] (Y : J → TestSpaceCategory κ) :
    IsZero (freeCondensedAbelian hκ (testSpaceFiniteCoproduct hκ Y)) := by
  have hzero : IsZero (⨁ fun j ↦ freeCondensedAbelian hκ (Y j)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    exact biproduct.hom_ext' _ _ (fun j ↦ isEmptyElim j)
  exact hzero.of_iso (freeCondensedFiniteCoproductIso hκ Y).symm

end Paper
