import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.Topology.Homeomorph.TransferInstance
import Paper.Topology.TestSpaceCategory

/-!
# A small model for the bounded test-space category

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the universe and isomorphism-class
sentence in the proof of Proposition 10.16, printed p. 72.

The full category of bounded spaces is large because its objects contain types. Its strict
cardinal bound nevertheless permits a small collection of representatives, in the same
universe as the underlying spaces. This lets abelian presheaf values stay in their original
universe when forming Kan extensions and sheafification.
-/

universe u

open CategoryTheory

namespace Paper

/-- Bounded compact Hausdorff spaces admit a small model in the universe of their carriers.

Source: the small-representatives sentence in the proof of Proposition 10.16, p. 72 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: fix a set `K : Type u` of cardinality `κ`. Every bounded space `U` has an injection
into `K`; identify its carrier with the image subset and transport its topology across the
resulting equivalence. This gives a homeomorphic compact Hausdorff space on a subset of `K`.
The collection of subsets of `K` together with topologies on them is a type in `Type u`:
for each subset `S`, a topology is a predicate on `Set S`. Retain the compact Hausdorff
structures of cardinality below `κ`. Give these representatives the continuous-map homs.
The resulting category is small in `u`, its functor into `TestSpaceCategory κ` is fully
faithful by its definition of homs, and it is essentially surjective by the transported
homeomorphisms. It is therefore an equivalence and witnesses `EssentiallySmall.{u}`.
For `κ = 0` there are no bounded spaces and the representative category is empty. For
nonzero `κ`, the empty carrier is allowed. This proof uses no uncountability, regularity,
or strong-limit assumption.
-/
theorem boundedTestSpaceCategory_essentiallySmall (κ : Cardinal.{u}) :
    EssentiallySmall.{u} (TestSpaceCategory κ) := by
  classical
  let R : Type u := Σ S : Set κ.out,
    {t : TopologicalSpace S // @CompactSpace S t ∧ @T2Space S t}
  let X : R → CompHaus.{u} := fun r ↦
    @CompHaus.of r.1 r.2.1 r.2.2.1 r.2.2.2
  have : ObjectProperty.EssentiallySmall.{u} (BoundedTestSpace κ) := by
    refine ⟨ObjectProperty.ofObj X, inferInstance, ?_⟩
    intro U hU
    obtain ⟨f⟩ : Nonempty (U ↪ κ.out) := (Cardinal.le_def _ _).mp (by
      simpa only [Cardinal.mk_out] using hU.le)
    let e : U ≃ Set.range f := Equiv.ofInjective f f.injective
    let t : TopologicalSpace (Set.range f) := e.symm.topologicalSpace
    let h : U ≃ₜ Set.range f := e.symm.homeomorph.symm
    let r : R := ⟨Set.range f, t, h.compactSpace, h.t2Space⟩
    exact ⟨X r, ObjectProperty.ofObj_apply X r, ⟨CompHausLike.isoOfHomeo h⟩⟩
  infer_instance

attribute [instance] boundedTestSpaceCategory_essentiallySmall

end Paper
