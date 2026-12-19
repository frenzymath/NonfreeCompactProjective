import Mathlib.Topology.ContinuousMap.Defs
import Paper.CategoryTheory.FreeCondensed

/-!
# Maps from the one-point test space

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.11(i) and its proof,
pp. 69–70. The proof identifies continuous maps `∗ → Y` with the points of `Y`.

The singleton is an object of the same bounded test-space category as `Y`.
Evaluation at its unique point is inverse to the continuous constant-map construction.
No nonemptiness assumption is imposed on `Y`.
-/

universe u

open CategoryTheory

namespace Paper

variable {κ : Cardinal.{u}}

/-- The one-point test space `∗` used in Lemma 10.11, pp. 69–70.

Its underlying compact Hausdorff space is `PUnit`; its cardinality is `1 < κ`
because the fixed bound is uncountable. This uses the original `κ`, without
enlarging the test site.
-/
def pointTestSpace (hκ : IsUncountableStrongLimit κ) : TestSpaceCategory κ :=
  ⟨CompHaus.of PUnit.{u+1}, by
    change Cardinal.mk PUnit.{u+1} < κ
    simpa only [Cardinal.mk_punit] using Cardinal.one_lt_aleph0.trans hκ.1⟩

/-- The map `∗ → Y` with value `y`, in the bounded test-space category.

Source: the point-map identification in the proof of Lemma 10.11(i), p. 70.
It is the continuous constant map, so it exists for each point `y` of `Y`.
-/
def testSpacePointMap (hκ : IsUncountableStrongLimit κ)
    (Y : TestSpaceCategory κ) (y : Y.obj) : pointTestSpace hκ ⟶ Y :=
  ObjectProperty.homMk (CompHausLike.const (pointTestSpace hκ).obj y)

/-- Evaluation at the unique point bijects maps `∗ → Y` with points of `Y`.

Source: Lemma 10.11(i), pp. 69–70, and its proof on p. 70 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: If two maps have the same value at `PUnit.unit`, they agree at every
point of their domain, since that domain is a singleton. Extensionality of
continuous maps and of the full-subcategory morphisms therefore makes the
maps equal. Conversely, for each `y : Y.obj`, the map `testSpacePointMap hκ Y y`
is continuous and evaluates to `y`, proving surjectivity. If `Y` is empty,
there are no maps from the nonempty singleton, so both sides are empty and
the same argument applies without any nonemptiness hypothesis on `Y`.
-/
theorem pointMap_bijective (hκ : IsUncountableStrongLimit κ)
    (Y : TestSpaceCategory κ) :
    Function.Bijective (fun f : pointTestSpace hκ ⟶ Y ↦ f.hom PUnit.unit) := by
  constructor
  · intro f g hfg
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext f.hom g.hom
    intro x
    have hx : x = PUnit.unit := by
      exact PUnit.ext x PUnit.unit
    rw [hx]
    exact hfg
  · intro y
    refine ⟨testSpacePointMap hκ Y y, ?_⟩
    rfl

/-- The point-map equivalence of Lemma 10.11(i), proof on p. 70.

The forward map is evaluation at the unique point of `∗`; the inverse data is
the actual continuous constant map `testSpacePointMap`, not an unspecified
chosen function. Its left-inverse proof uses `pointMap_bijective`.
-/
def pointMapEquiv (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ) :
    (pointTestSpace hκ ⟶ Y) ≃ Y.obj where
  toFun f := f.hom PUnit.unit
  invFun := testSpacePointMap hκ Y
  left_inv _ := (pointMap_bijective hκ Y).1 rfl
  right_inv _ := rfl

end Paper
