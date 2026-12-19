import Paper.Tree.StationarySumInclusion
import Paper.Tree.TaggedSumLabelInclusion

/-! # Types under enlargement of a stationary tagged sum

Source: Proposition 7.21, first construction paragraph, printed p. 56 of
`literature/nonfree_tree_algebra_lecture.pdf`, using Definition 4.11 and Proposition 3.7.
-/

namespace Paper

universe u v

/-- The literal inclusion fixes the common root. Source: Definition 4.11, p. 27. -/
theorem stationaryTaggedSumInclusion_root
    {H K : Set (Ordinal.{u})}
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hK : K ⊆ Set.Iio (Cardinals.lam.{u}).ord) (hHK : H ⊆ K) :
    stationaryTaggedSumInclusion hH hK hHK (stationaryTaggedSum H hH).root =
      (stationaryTaggedSum K hK).root := by
  simp [stationaryTaggedSumInclusion, Tree.root]

/-- Inclusion of tag sets preserves the whole quantifier-free truth record.

Source: Proposition 7.21, inclusion paragraph, p. 56; Definition 4.11,
pp. 26–27, and Proposition 3.7, p. 14.

Proof: include the ambient label sets by the order embedding sending each
scalar to the scalar with the same underlying ordinal. The subset assumption
on tags ensures that this scalar still belongs to the larger ambient label
set. Apply this embedding entrywise to triples, terminal nodes, and branches.
The explicit shift formula shows that shifting with the same tag commutes
with this entrywise inclusion; both sides have identical underlying ordinal
coordinates. The nonroot representation chosen by stationaryTaggedSumInclusion
therefore gives exactly this map, and the root branch does too. It is injective,
fixes the root, and commutes with every restriction. Lengths and initial segments,
raw-prefix equality, sibling order, and the existence of an actual triple are
preserved and reflected, since the scalar map is an order embedding and the
node constructors are unchanged. The same is true of the successor predicate,
by restriction commutation and injectivity. Hence this map is an embedding of
the common first-order tree language. Induction on terms and quantifier-free
formulas, or the realization theorem for such an embedding, proves equality of
the truth records on any common slot type. Empty tag sets, roots, branches,
repeated tuple entries, and infinite slot types require no exception. -/
theorem stationaryTaggedSumInclusion_qftp
    {H K : Set (Ordinal.{u})}
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hK : K ⊆ Set.Iio (Cardinals.lam.{u}).ord) (hHK : H ⊆ K)
    {ι : Type v} (a : ι → (stationaryTaggedSum H hH).Node) :
    Tree.qftp a = Tree.qftp (stationaryTaggedSumInclusion hH hK hHK ∘ a) := by
  classical
  apply Tree.qftp_mapLabels (TaggedSum.labelsInclusion (Cardinals.lam.{u}).ord hHK)
    (stationaryTaggedSumInclusion hH hK hHK)
  intro x
  unfold stationaryTaggedSumInclusion
  split
  · rename_i hx
    simp only [Tree.root]
    rw [hx]
    rfl
  · rename_i hx
    extract_lets hrep p hp xi
    change TaggedSum.shift _ K xi p.2 = _
    rw [← hp.2.2]
    exact (TaggedSum.mapLabels_shift _ hHK p.1 p.2).symm

end Paper
