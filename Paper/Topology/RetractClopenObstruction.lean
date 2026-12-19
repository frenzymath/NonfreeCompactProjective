import Mathlib.Topology.Category.Stonean.Basic
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# A retraction with a clopen obstruction

Definition 10.13, page 70 of `literature/nonfree_tree_algebra_lecture.pdf`.
This module records the purely topological hypotheses of the paper's criterion.
-/

namespace Paper

universe u v

/-- The conditions of Definition 10.13, page 70 of
`literature/nonfree_tree_algebra_lecture.pdf`, for a specified section `i` and retraction `r`.

`S` and `T` are extremally disconnected compact Hausdorff spaces. The section image is
`Set.range i`. The clopen subsets `C` and `V` have the subspace topologies inherited from `S`
and the original `T`, respectively. The obstruction concerns every continuous map `C → V`.
There is no cardinality restriction in this definition.

The paper's explanatory assertions follow from the retraction identity: applying `r` to
`i t₁ = i t₂` proves injectivity of `i`. A continuous injection from compact `T` to Hausdorff
`S` is a closed embedding. On its range, the continuous restriction of `r` is the inverse
of `i`: the two inverse identities follow from `r (i t) = t` and writing a range point as
`i t`. Thus the original `T` is homeomorphic to that closed image. Finally, a complement
is dense exactly when the original set has empty interior: a nonempty open subset of the
set contradicts density, and an open neighborhood missing the complement contradicts
empty interior. Since the image is closed, this is precisely nowhere density of the image.
-/
structure RetractClopenObstruction {S : Stonean.{u}} {T : Stonean.{v}}
    (i : C(T, S)) (r : C(S, T)) : Prop where
  /-- The source of the retraction is nonempty, as required in Definition 10.13. -/
  source_nonempty : Nonempty S
  /-- The target of the retraction is nonempty, as required in Definition 10.13. -/
  target_nonempty : Nonempty T
  /-- The specified map `i` is a section of `r` (Definition 10.13). -/
  retract : Function.LeftInverse r i
  /-- The complement of the section image is dense (Definition 10.13(i)). -/
  dense_compl : Dense (Set.range i)ᶜ
  /-- No nonempty clopen off the section image surjects continuously onto a nonempty
  clopen of `T` (Definition 10.13(ii)). -/
  no_clopen_surjection :
    ∀ (C : Set S) (V : Set T), IsClopen C → C.Nonempty →
      IsClopen V → V.Nonempty → Disjoint C (Set.range i) →
      ∀ f : C(C, V), ¬ Function.Surjective f

end Paper
