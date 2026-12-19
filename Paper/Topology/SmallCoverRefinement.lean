import Paper.CategoryTheory.SitePair
import Paper.Topology.SmallRangeFactor

/-!
# Refining a larger cover by smaller test spaces

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.15 and its proof,
printed p. 72.

Every finite cover in the larger bounded compact-Hausdorff site over a smaller
test space has a finite covering refinement consisting of smaller test spaces.
The refinement is indexed by `Fin n`, allowing `n = 0` for an empty target.
-/

universe u v

open CategoryTheory

namespace Paper

/-- A finite larger-site cover of a smaller test space admits a finite
smaller-site covering refinement, with every refining arrow factoring through
one of the original cover arrows.

Source: Lemma 10.15, printed p. 72 of
`literature/nonfree_tree_algebra_lecture.pdf`. The hypotheses on both bounds
are those fixed at the start of §10.5. The original finite index type may lie
in any universe; the refining family is indexed by `Fin n`.

Proof: If `U` is empty, take `n = 0`; joint surjectivity and the factorization
condition are then vacuous. Otherwise, first reindex the original finite
family by `Fin m` so that its topological disjoint union `Y` is a compact
Hausdorff space in the universe of the test spaces. Joint surjectivity lets
us choose one lift of each point of `U` to `Y`. Let `E` be the set of these
lifts and let `H` be its closure in `Y`. The composite `H → Y → U` is
continuous and surjective, and `H` is compact Hausdorff. The chosen-lift map
is injective because its composite to `U` is the identity, so
`|E| = |U| < κ`.

For each point `h` of `H`, the traces on the dense set `E` of its open
neighborhoods have the finite-intersection property: a finite intersection
is again a neighborhood of `h` and meets `E`. They generate a proper filter
on `E`, which extends to an ultrafilter. A single ultrafilter cannot contain
the neighborhood traces of two distinct points, since Hausdorff separation
gives disjoint neighborhoods. Choosing one such ultrafilter for each `h`
therefore injects `H` into the set of ultrafilters on `E`, a subset of the
double power set of `E`. Hence `|H| ≤ 2 ^ (2 ^ |E|) < κ`, with the strict
inequality obtained by applying the strong-limit property twice.

Each summand `Y i` is clopen in the finite disjoint union. Thus its preimage
`H ∩ Y i` is compact Hausdorff and has cardinality at most `|H| < κ`. These
pieces are smaller test spaces, their composites to `U` are jointly
surjective, and their inclusions into the corresponding `Y i` give the
required factorizations. Reindexing back provides the original indices in
the conclusion. This uses no regularity of either cardinal.
-/
theorem exists_small_cover_refinement
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ')
    {U : TestSpaceCategory κ} {I : Type v} [Fintype I]
    (Y : I → TestSpaceCategory κ')
    (q : ∀ i, Y i ⟶ (boundedSiteInclusion hκκ'.le).obj U)
    (hq : IsCoveringFamily ((boundedSiteInclusion hκκ'.le).obj U) Y q) :
    ∃ (n : ℕ) (V : Fin n → TestSpaceCategory κ) (p : ∀ a, V a ⟶ U),
      IsCoveringFamily U V p ∧
        ∀ a, ∃ (i : I)
          (f : (boundedSiteInclusion hκκ'.le).obj (V a) ⟶ Y i),
          f ≫ q i = (boundedSiteInclusion hκκ'.le).map (p a) := by
  classical
  choose V g hg using fun i ↦ exists_small_range_factor hκ.2 U.property (q i).hom
  let p : ∀ i, V i ⟶ U := fun i ↦ ObjectProperty.homMk (g i ≫ (q i).hom)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, (fun a ↦ V (e a)), (fun a ↦ p (e a)), ?_, ?_⟩
  · intro x
    obtain ⟨i, y, hy⟩ := hq x
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨z, hz⟩ := hg (e a) ⟨y, hy⟩
    exact ⟨a, z, hz⟩
  · intro a
    exact ⟨e a, ObjectProperty.homMk (g (e a)), rfl⟩

end Paper
