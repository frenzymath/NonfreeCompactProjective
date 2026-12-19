import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Topology.Category.CompHausLike.Limits
import Paper.CategoryTheory.BoundedCondensed
import Paper.Topology.CoveringFamily
import Paper.Topology.TestSpaceOverlap

/-!
# The pair of bounded compact-Hausdorff sites

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 10.1--10.2
and the opening of §10.5, printed pp. 65--66 and p. 72.

For uncountable strong-limit cardinals `κ < κ'`, the two sites use all compact
Hausdorff spaces of cardinality strictly below the relevant bound.  Their
morphisms are all continuous maps and their covers are finite jointly
surjective families.  In particular, no extremal-disconnectedness condition is
part of either site.
-/

universe u

open CategoryTheory Opposite

namespace Paper

/-- The identity-on-underlying-space inclusion of the two bounded test sites.

The object-property inclusion is available for every inequality `κ ≤ κ'`;
uncountable strong-limit hypotheses are supplied by the paper-specific site
pair theorem below.  Since both categories are full subcategories of
`CompHaus`, the map on morphisms is the same continuous map.

Source: Definitions 10.1--10.2 and §10.5, pp. 65--66, 72.
-/
def boundedSiteInclusion {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') :
    TestSpaceCategory κ ⥤ TestSpaceCategory κ' :=
  ObjectProperty.ιOfLE (fun U hU => lt_of_lt_of_le hU hκκ')

/-- The bounded-site inclusion is full and faithful.

Source: the identity-on-maps observation in the opening paragraph of §10.5,
p. 72.  This is inherited from Mathlib's full-subcategory inclusion.
-/
def boundedSiteInclusionFullyFaithful {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') :
    (boundedSiteInclusion hκκ').FullyFaithful := by
  simpa [boundedSiteInclusion] using
    (ObjectProperty.fullyFaithfulιOfLE
      (P := BoundedTestSpace κ) (P' := BoundedTestSpace κ')
      (fun U hU => lt_of_lt_of_le hU hκκ'))

/-- Precomposition by the opposite of the bounded-site inclusion on presheaves.

Source: Definition 10.2 and the restriction construction in §10.5, pp. 66,
72.  It is the ordinary functor-category precomposition operation; no sheaf
condition is asserted by this definition.
-/
def boundedPresheafRestriction {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ') :
    ((TestSpaceCategory κ')ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      ((TestSpaceCategory κ)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (Functor.whiskeringLeft (TestSpaceCategory κ)ᵒᵖ
    (TestSpaceCategory κ')ᵒᵖ AddCommGrpCat.{u}).obj
      (boundedSiteInclusion hκκ').op

/-- The identity-on-maps inclusion carries a finite jointly-surjective family
from the smaller site to a covering family in the larger site.

Source: the cover comparison in §10.5, p. 72.  To prove this, take a point
of the smaller target, use `hq` to choose an index and a point in its source,
and observe that the inclusion is identity on the underlying continuous maps.
This also covers `J = Empty`, the empty cover of the empty space.
-/
theorem isCoveringFamily_of_boundedSiteInclusion
    {κ κ' : Cardinal.{u}} (hκκ' : κ ≤ κ')
    {U : TestSpaceCategory κ} {J : Type u} [Fintype J]
    (Uj : J → TestSpaceCategory κ) (q : ∀ j, Uj j ⟶ U)
    (hq : @IsCoveringFamily κ U J _ Uj q) :
    @IsCoveringFamily κ' ((boundedSiteInclusion hκκ').obj U) J _
      (fun j => (boundedSiteInclusion hκκ').obj (Uj j))
      (fun j => (boundedSiteInclusion hκκ').map (q j)) := by
  exact hq

/-- The underlying compact Hausdorff overlap is unchanged by passing to the
larger bound.

Source: the overlap paragraph after Definition 10.1, p. 66.  Both sides use
Mathlib's explicit compact-Hausdorff pullback, and the inclusion functor is
identity on the underlying continuous maps.
-/
theorem boundedOverlap_obj_eq_after_inclusion
    {κ κ' : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hκ' : Cardinal.aleph0 ≤ κ') (hκκ' : κ ≤ κ')
    {U V W : TestSpaceCategory κ}
    (f : V ⟶ U) (g : W ⟶ U) :
    (testSpaceOverlap hκ f g).obj =
      (testSpaceOverlap hκ'
        ((boundedSiteInclusion hκκ').map f)
        ((boundedSiteInclusion hκκ').map g)).obj := by
  rfl

/-- The finite disjoint union of bounded test spaces, computed in `CompHaus`.

Source: the finite-union construction in the overlap paragraph of Definition
10.1, p. 66.  The explicit coproduct is the usual topological disjoint union.
-/
def boundedFiniteDisjointUnion
    {κ : Cardinal.{u}} {J : Type u} [Fintype J]
    (U : J → TestSpaceCategory κ) : CompHaus :=
  CompHausLike.finiteCoproduct (fun j => (U j).obj)

/-- A finite disjoint union of bounded test spaces is still strictly below an
uncountable bound.

Source: the finite-union size comparison in the overlap paragraph of
Definition 10.1, p. 66.  For a finite index type, bound all summand
cardinalities by the maximum of `ℵ₀` and the finitely many summand sizes.
This maximum is still below the uncountable `κ`, and the finite sigma has no
larger cardinality.  No regularity or inaccessibility assumption is used.
-/
theorem bounded_finite_disjoint_union_bounded
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    {J : Type u} [Fintype J] (U : J → TestSpaceCategory κ) :
    BoundedTestSpace κ (boundedFiniteDisjointUnion U) := by
  change Cardinal.mk (Σ j, (U j).obj) < κ
  rw [Cardinal.mk_sigma]
  apply (Cardinal.sum_le_mk_mul_iSup _).trans_lt
  apply Cardinal.mul_lt_of_lt hκ.1.le
  · rw [Cardinal.mk_fintype]
    exact Cardinal.natCast_lt_aleph0.trans hκ.1
  · by_cases hJ : Nonempty J
    · have hi : (⨆ j, Cardinal.mk (U j).obj) ∈
          Set.range (fun j ↦ Cardinal.mk (U j).obj) := Finite.ciSup_mem _
      rcases hi with ⟨j, hj⟩
      rw [← hj]
      exact (U j).property
    · simp [not_nonempty_iff.mp hJ]
      exact Cardinal.aleph0_pos.trans hκ.1

/-- Restricting a larger-site abelian sheaf along the inclusion is again a
smaller-site abelian sheaf.

Source: the sheaf restriction paragraph in §10.5, p. 72.  A matching family
for a smaller finite cover is the same matching family in the larger site,
because the inclusion is full and faithful and preserves the underlying maps
and overlaps.  The larger sheaf supplies a unique glued section in the value
at the same target object, which is the value of the precomposed presheaf.
Thus precomposition satisfies the smaller-site sheaf condition.
-/
theorem boundedPresheafRestriction_isSheaf
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ')
    (F : CondensedAbelianGroups κ' hκ') :
    Presheaf.IsSheaf (generatedTopology κ hκ.1.le)
      ((boundedPresheafRestriction hκκ'.le).obj
        ((sheafToPresheaf (generatedTopology κ' hκ'.1.le)
          AddCommGrpCat.{u}).obj F)) := by
  apply (sheafEqualizerCriterion hκ.1.le _).2
  intro J _ U Uj q hq m hm
  exact (sheafEqualizerCriterion hκ'.1.le F.obj).1 F.property
    ((boundedSiteInclusion hκκ'.le).obj U)
    (fun j ↦ (boundedSiteInclusion hκκ'.le).obj (Uj j))
    (fun j ↦ (boundedSiteInclusion hκκ'.le).map (q j))
    (isCoveringFamily_of_boundedSiteInclusion hκκ'.le Uj q hq) m hm

/-- The restriction functor on condensed abelian groups induced by the bounded
site inclusion.

Source: Definition 10.2 and §10.5, pp. 66 and 72.  Its underlying presheaf is
precomposition by `boundedSiteInclusion hκκ'`; the named sheaf theorem above
supplies the target sheaf property.
-/
noncomputable def boundedSiteRestriction
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ') :
    CondensedAbelianGroups κ' hκ' ⥤ CondensedAbelianGroups κ hκ :=
  ObjectProperty.lift
    (Presheaf.IsSheaf (generatedTopology κ hκ.1.le))
    ((sheafToPresheaf (generatedTopology κ' hκ'.1.le)
      AddCommGrpCat.{u}) ⋙ boundedPresheafRestriction hκκ'.le)
    (fun F => boundedPresheafRestriction_isSheaf hκ hκ' hκκ' F)

/-- On every larger-site sheaf, the restriction functor has exactly the
precomposed presheaf as its underlying object.

Source: the restriction construction in §10.5, p. 72.
-/
@[simp] theorem boundedSiteRestriction_obj_underlying
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ')
    (F : CondensedAbelianGroups κ' hκ') :
    (sheafToPresheaf (generatedTopology κ hκ.1.le)
      AddCommGrpCat.{u}).obj ((boundedSiteRestriction hκ hκ' hκκ').obj F) =
      (boundedPresheafRestriction hκκ'.le).obj
        ((sheafToPresheaf (generatedTopology κ' hκ'.1.le)
          AddCommGrpCat.{u}).obj F) := rfl

end Paper
