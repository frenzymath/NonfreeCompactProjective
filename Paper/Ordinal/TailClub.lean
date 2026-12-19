import Paper.Ordinal.ClubStationary

/-!
# Strict tails are club

Example 4.7 of `literature/nonfree_tree_algebra_lecture.pdf` (printed page 24).
 -/

namespace Paper

universe u

/-- For an uncountable regular cardinal `κ`, the strict tail above any
`b < κ` is a club subset of the ordinals below `κ`.

Source: Example 4.7, `literature/nonfree_tree_algebra_lecture.pdf`, p. 24.

Proof: Let `T = Set.Ioi b`. If `A` is a nonempty subset of `T` whose least
upper bound remains below `κ`, choose `a ∈ A`. Since `b < a` and `a` is below
the least upper bound, the least upper bound is again in `T`; hence `T` is
closed. For any `a < κ`, the infinite initial ordinal `κ.ord` has no greatest
element. Choose an ordinal strictly above `max a b`; it is still below `κ`, is
above `a`, and belongs to `T`. Thus `T` is strictly unbounded. The two
properties are exactly `Paper.IsClubIn κ T`.
 -/
theorem strict_tail_is_club {κ : Cardinal.{u}}
    (hκ : Paper.IsRegularCardinal κ)
    (hκ_uncountable : Cardinal.aleph0 < κ)
    (b : κ.ord.ToType) :
    Paper.IsClubIn κ (Set.Ioi b) := by
  refine ⟨?_, ?_⟩
  · unfold Paper.IsClosedIn
    intro d hd hne hdir a ha
    rcases hne with ⟨x, hx⟩
    exact (hd hx).trans_le (ha.1 hx)
  · unfold Paper.IsUnboundedIn
    letI : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
    intro a
    obtain ⟨c, hc⟩ := exists_gt (max a b)
    exact ⟨c, (le_max_right a b).trans_lt hc,
      (le_max_left a b).trans_lt hc⟩

end Paper
