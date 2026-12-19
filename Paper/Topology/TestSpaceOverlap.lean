import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Category.CompHaus.Limits
import Paper.Topology.TestSpaceCategory

/-!
# Pairwise overlaps of bounded test spaces

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.1 and the
overlap paragraph, pp. 65–66.

We use Mathlib's explicit compact Hausdorff pullback, `CompHausLike.pullback`.
Its underlying space is literally the subtype of pairs with equal images, with
the topology induced from the product. The theorem below records closedness,
compact Hausdorffness, and the strict cardinal bound. The bounded object and its
two projections then use the existing Mathlib construction unchanged.

Only `ℵ₀ ≤ κ` is needed here. For the paper's fixed uncountable strong-limit
cardinal, this follows from `IsUncountableStrongLimit κ` by taking `.1.le`.
Neither regularity nor strong-limit closure is needed for this finite product.
-/

universe u

open CategoryTheory

namespace Paper

variable {κ : Cardinal.{u}} {U V W : TestSpaceCategory κ}

/-- An overlap is a closed compact Hausdorff subspace and remains strictly `κ`-small.

Source: Definition 10.1, overlap paragraph, pp. 65–66 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The two maps on `V.obj × W.obj` are `f.hom ∘ Prod.fst` and
`g.hom ∘ Prod.snd`. They are continuous, and the codomain `U.obj` is Hausdorff,
so their equalizer is closed (`isClosed_eq`). The product is compact Hausdorff;
a closed subspace is compact, and every subspace is Hausdorff. These are also
the instances already carried by Mathlib's explicit `CompHausLike.pullback`.

The subtype inclusion into `V.obj × W.obj` is injective, so
`Cardinal.mk_le_of_injective Subtype.val_injective` bounds the size of the
overlap by that of the product. By `Cardinal.mk_prod` the latter is the product
of the two cardinalities. The object properties of `V` and `W` give strict
bounds below `κ`, and `Cardinal.mul_lt_of_lt hκ V.property W.property` gives a
strict bound for their product. Transitivity gives the required strict bound
for the overlap. Empty factors and empty overlaps cause no exception, and the
argument does not assume that `κ` is regular.
-/
theorem testSpaceOverlap_properties (hκ : Cardinal.aleph0 ≤ κ)
    (f : V ⟶ U) (g : W ⟶ U) :
    IsClosed {p : V.obj × W.obj | f.hom p.1 = g.hom p.2} ∧
      CompactSpace (CompHausLike.pullback f.hom g.hom) ∧
      T2Space (CompHausLike.pullback f.hom g.hom) ∧
      BoundedTestSpace κ (CompHausLike.pullback f.hom g.hom) := by
  refine ⟨isClosed_eq (f.hom.hom.hom.continuous.comp continuous_fst)
    (g.hom.hom.hom.continuous.comp continuous_snd), inferInstance, inferInstance, ?_⟩
  change Cardinal.mk {p : V.obj × W.obj // f.hom p.1 = g.hom p.2} < κ
  calc
    Cardinal.mk {p : V.obj × W.obj // f.hom p.1 = g.hom p.2} ≤
        Cardinal.mk (V.obj × W.obj) :=
      Cardinal.mk_le_of_injective Subtype.val_injective
    _ = Cardinal.mk V.obj * Cardinal.mk W.obj := (Cardinal.mul_def _ _).symm
    _ < κ := Cardinal.mul_lt_of_lt hκ V.property W.property

/-- The pairwise overlap as an object of the paper's bounded test-space category.

Source: Definition 10.1, overlap paragraph, p. 66. The underlying compact
Hausdorff space is Mathlib's explicit fiber product. Only the proof of its
cardinal bound is supplied by `testSpaceOverlap_properties`; its points,
topology, compactness, and Hausdorffness are already defined in Mathlib.
-/
def testSpaceOverlap (hκ : Cardinal.aleph0 ≤ κ) (f : V ⟶ U) (g : W ⟶ U) :
    TestSpaceCategory κ :=
  ⟨CompHausLike.pullback f.hom g.hom, (testSpaceOverlap_properties hκ f g).2.2.2⟩

/-- The continuous projection from an overlap to its first factor.

Source: Definition 10.1, overlap paragraph, p. 66. This is Mathlib's first
coordinate projection, viewed as a morphism in the full bounded subcategory.
-/
def testSpaceOverlapFst (hκ : Cardinal.aleph0 ≤ κ) (f : V ⟶ U) (g : W ⟶ U) :
    testSpaceOverlap hκ f g ⟶ V :=
  ObjectProperty.homMk (CompHausLike.pullback.fst f.hom g.hom)

/-- The continuous projection from an overlap to its second factor.

Source: Definition 10.1, overlap paragraph, p. 66. This is Mathlib's second
coordinate projection, viewed as a morphism in the full bounded subcategory.
-/
def testSpaceOverlapSnd (hκ : Cardinal.aleph0 ≤ κ) (f : V ⟶ U) (g : W ⟶ U) :
    testSpaceOverlap hκ f g ⟶ W :=
  ObjectProperty.homMk (CompHausLike.pullback.snd f.hom g.hom)

end Paper
