import Paper.Tree.StationarySum

/-!
# Inclusion of one stationary tagged sum into a larger sum

Source: Definition 4.11, pp. 26–27, and Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.

The two sums have different ambient label subtypes. The inclusion fixes the
common root and reads a nonroot node in its unique tagged summand, then shifts
that same source node with the same ordinal tag into the larger ambient subtype.
Thus every underlying ordinal coordinate remains unchanged. All data are explicit;
the witness extracted below is the representation already present in membership.
-/

noncomputable section

namespace Paper

universe u

/-- The literal inclusion of tagged sums when their tag sets are nested.

Source: Definition 4.11 and the inclusion paragraph following Definition 7.11,
pp. 27 and 50. The source membership predicate provides a tagged representation
of each nonroot node; uniqueness from `TaggedSum.construction_validity` makes
the resulting value independent of the representation witness. The tag and
unshifted node are retained, so this is inclusion of the displayed ordinal nodes,
including all finite nodes, branches, and the one shared root.
-/
def stationaryTaggedSumInclusion {H K : Set (Ordinal.{u})}
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hK : K ⊆ Set.Iio (Cardinals.lam.{u}).ord) (hHK : H ⊆ K)
    (v : (stationaryTaggedSum H hH).Node) : (stationaryTaggedSum K hK).Node := by
  classical
  by_cases hv : v.val = .root
  · exact (stationaryTaggedSum K hK).root
  · have hrep : ∃ p : H × RawNode (Set.Iio (Cardinals.lam.{u}).ord),
        p.2 ∈ stationarySummands H hH p.1 ∧ p.2 ≠ .root ∧
          TaggedSum.shift (Cardinals.lam.{u}).ord H p.1 p.2 = v.val := by
      rcases v.property with hroot | ⟨xi, w, hw, hnw, heq⟩
      · exact (hv hroot).elim
      · exact ⟨(xi, w), hw, hnw, heq⟩
    let p := Classical.choose hrep
    have hp := Classical.choose_spec hrep
    let xi : K := ⟨p.1.val, hHK p.1.property⟩
    refine ⟨TaggedSum.shift (Cardinals.lam.{u}).ord K xi p.2, ?_⟩
    exact Or.inr ⟨xi, p.2, hp.1, hp.2.1, rfl⟩

end Paper
