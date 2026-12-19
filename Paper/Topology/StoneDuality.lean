import Paper.Topology.Stone
import Paper.BooleanAlgebra.Interval
import Paper.Topology.StoneIntervals

/-!
# Stone duality

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 9.2, pp. 63–64.

The representation maps in this statement are specified on their underlying sets and points.
Thus the isomorphisms represent the paper's canonical correspondences, including the action
on homomorphisms and on relative Boolean algebras, rather than unspecified isomorphic objects.
An order isomorphism between Boolean algebras preserves all Boolean operations, so `≃o`
expresses exactly a Boolean algebra isomorphism. General Stone spaces use Mathlib's `Profinite`.
No nontriviality or nonemptiness hypothesis is imposed.
-/

open TopologicalSpace Topology
open scoped Topology

namespace Paper

universe u v

/-- Proposition 9.2 (Stone duality), pp. 63–64 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The ultrafilter space is compact Hausdorff and totally disconnected; its clopen algebra
is identified with the original Boolean algebra by `b ↦ [b]`. For any Stone space, the
inverse representation sends a point to the ultrafilter of its clopen neighborhoods.
The equivalence on maps sends `f` to inverse image of ultrafilters. It takes injective
homomorphisms exactly to continuous surjections, and surjective homomorphisms exactly
to closed embeddings. Finally, the interval below `b` is both the clopen algebra of `[b]`
and, on taking its Stone space, the clopen subspace `[b]`, with the indicated point formula.

Proof: Every ultrafilter contains exactly one of `b` and `bᶜ` by Lemma 2.13. Thus `[bᶜ]`
is the complement of `[b]`, and filterhood gives `[b ⊓ c] = [b] ∩ [c]`. Distinct points
differ on membership of some element and are separated by these complementary basic opens.
The basic opens therefore give a clopen basis, Hausdorffness and total disconnectedness.
If a basic-open cover had no finite subcover, every finite meet of its complementary
elements would be nonzero. The proper filter they generate extends to an ultrafilter by
Lemma 2.13. That point belongs to none of the covering basic opens, a contradiction.
Refining arbitrary covers by basic opens proves compactness. Every clopen is compact,
so a cover by contained basic opens has a finite subcover. Their union is the basic open
of their finite join, proving surjectivity of the representation. Homomorphisms to `Bool`
separate distinct Boolean elements by Lemma 2.13, proving injectivity. The formulas for
intersections and complements give preservation of Boolean operations and order.

For a Stone space `X`, the clopens containing a point form an ultrafilter. Conversely,
an ultrafilter of clopens has the finite intersection property, so compactness gives a
point in their intersection. Clopen separation gives uniqueness. Every clopen outside
the ultrafilter has its complement in it, so this point belongs exactly to its members.
The resulting bijection and its inverse respect the clopen bases, hence are continuous.

For `f : A → B`, inverse image of an ultrafilter is the true fiber of its characteristic
homomorphism composed with `f`, so Lemma 2.13 makes it an ultrafilter. The preimage of `[a]`
is `[f a]`, proving continuity. Conversely, pullback by a continuous map preserves the
Boolean operations on clopens. Conjugating this homomorphism by the two representation
isomorphisms gives `f`. Its basic-open preimage formula determines `f` uniquely by
separation of Boolean elements, and determines the continuous map uniquely by separation
of ultrafilters. These constructions give the asserted equivalence of maps.

If `f` is injective, the images of the members of an ultrafilter on `A` have nonzero finite
meets. Extend their generated proper filter on `B` using Lemma 2.13. Its inverse image
contains the original ultrafilter and equals it by maximality, proving surjectivity on
points. Conversely, a surjection on points has injective pullback on subsets and thus on
the represented Boolean algebras. If `f` is surjective, its map on ultrafilters is injective
and hence a closed embedding from compact to Hausdorff. Conversely, the range of a closed
embedding is closed. Every clopen of that range extends to a clopen of the target: its
relative complement is closed in the target, so cover the given compact clopen by basic
clopen neighborhoods avoiding that complement and take a finite union. Pullback on clopens
is therefore surjective, and the representations imply that `f` is surjective.

Finally, a clopen of `[b]` is clopen in the whole space because `[b]` is clopen. It is `[a]`
for a unique `a ≤ b`, by the representation and its order reflection. This gives the
interval isomorphism, including relative complement. The subspace `[b]` is itself Stone.
Apply its point representation and the interval isomorphism to obtain the final
homeomorphism. Its ultrafilter contains `a ≤ b` exactly when the corresponding ambient
ultrafilter contains `a`, which is the asserted formula. These arguments also cover
the trivial algebra and `b = 0`, whose Stone spaces are empty. -/
theorem stoneDuality (B : Type u) [BooleanAlgebra B] :
    CompactSpace (Stone B) ∧ T2Space (Stone B) ∧ TotallyDisconnectedSpace (Stone B) ∧
    (∃ e : B ≃o Clopens (Stone B), ∀ b : B, (e b : Set (Stone B)) = Stone.basic b) ∧
    (∀ X : Profinite.{v}, ∃ e : X ≃ₜ Stone (Clopens X),
      ∀ (x : X) (c : Clopens X), c ∈ (e x).val ↔ x ∈ c) ∧
    (∀ (A : Type v) [BooleanAlgebra A],
      ∃ e : BoundedLatticeHom A B ≃ C(Stone B, Stone A),
        (∀ (f : BoundedLatticeHom A B) (U : Stone B) (a : A),
          a ∈ (e f U).val ↔ f a ∈ U.val) ∧
        (∀ f : BoundedLatticeHom A B,
          (Function.Injective f ↔ Function.Surjective (e f)) ∧
          (Function.Surjective f ↔ IsClosedEmbedding (e f)))) ∧
    (∀ b : B,
      (∃ e : BooleanInterval b ≃o Clopens (Stone.basic b),
        ∀ (a : BooleanInterval b) (U : Stone.basic b), U ∈ e a ↔ (a : B) ∈ U.val.val) ∧
      (∃ e : Stone (BooleanInterval b) ≃ₜ Stone.basic b,
        ∀ (U : Stone (BooleanInterval b)) (a : BooleanInterval b),
          a ∈ U.val ↔ (a : B) ∈ (e U).val.val)) := by
  obtain ⟨hc, hh, hd, he⟩ := Stone.representation B
  exact ⟨hc, hh, hd, he, Stone.recovery, fun A _ ↦ Stone.mapCorrespondence A B,
    Stone.intervalCorrespondence⟩

end Paper
