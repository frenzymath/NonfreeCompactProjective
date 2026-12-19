import Paper.Ordinal.BoundsCofinality
import Paper.Ordinal.ClubStationary
import Paper.Ordinal.ClubMathlib

/-!
# Intersections of clubs and their stationary-set consequences

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.8 and its complete
proof, printed page 25, using Definitions 4.2 and 4.6 on pages 22--24.

All sets have carrier `κ.ord.ToType`, so their elements are already ordinals
strictly below the initial ordinal of `κ`. Families of sets are themselves sets:
`Cardinal.mk 𝒞 < κ` means fewer than `κ` distinct clubs, and likewise for a family
of nonstationary sets. No nonemptiness assumption is imposed on either family.
-/

namespace Paper

universe u

/-- The intersection of fewer than `κ` clubs in an uncountable regular cardinal
is club; unions of fewer than `κ` nonstationary sets are nonstationary; and
removing a bounded set from a stationary set preserves stationarity.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.8 and its proof,
printed page 25. The notions are those of Definitions 4.2 and 4.6.

Proof: Intersections inherit closure: a nonempty subset of the intersection is
contained in each club, so any supremum below `κ` belongs to each of them. For the
empty family the intersection is the whole ordinal below `κ`, which is closed
and unbounded because an infinite initial ordinal has no greatest element.

For a nonempty family, enumerate its distinct clubs as `C_i` for `i < μ`, where
`μ` is a nonzero initial ordinal of cardinality less than `κ`. Fix `b < κ` and
visit these clubs in the order `μ * ω`, repeating one complete round for each
natural number. At each position choose a member of the current club strictly
above `b` and above a bound for every earlier choice. The set of positions has
cardinality `max (Cardinal.mk μ.ToType) aleph0 < κ`, using uncountability. Each
set of earlier choices consequently has size less than `κ`, so regularity bounds
it strictly below `κ` and unboundedness supplies the next choice. The same
regularity argument bounds all choices, and their supremum `δ` is below `κ`.
For each fixed `i`, the choices made in `C_i` are cofinal in `δ`: a choice in a
later round exceeds every choice of an earlier round. Their nonempty set has
supremum `δ`, so closure gives `δ ∈ C_i`. All choices exceed `b`, hence `b < δ`.
Thus the intersection is unbounded as well as closed.

For each member `A` of a small family of nonstationary sets choose a club `C_A`
disjoint from `A`. The range of these clubs has cardinality at most that of the
original family, hence less than `κ`. Its intersection is club by the first
clause and misses every `A`, and therefore misses their union. This includes the
empty family, whose union is empty and whose witnessing club is the whole ordinal.

Finally, let `S` be stationary and let `A` have an upper bound `b < κ`. The strict
tail `T = {δ | b < δ}` is disjoint from `A`. It is unbounded because `κ` has no
greatest element. It is closed because the supremum of a nonempty subset of `T`
is at least one of its members and is therefore strictly above `b`. For any
club `D`, the first clause applied to the at-most-two-element family `{D, T}`
makes `D ∩ T` club. Stationarity supplies a point in `S ∩ D ∩ T`, which also
lies in `(S \ A) ∩ D`. Every club thus meets `S \ A`, proving its stationarity.

The projections are respectively the club-intersection assertion, the
nonstationary-union assertion, and the bounded-deletion assertion. In the last
clause the bound is non-strict, so `A` may contain its upper bound itself.
-/
theorem club_intersections {κ : Cardinal.{u}} (hregular : IsRegularCardinal κ)
    (huncountable : Cardinal.aleph0 < κ) :
    (∀ 𝒞 : Set (Set κ.ord.ToType), Cardinal.mk 𝒞 < κ →
      (∀ C ∈ 𝒞, IsClubIn κ C) → IsClubIn κ (⋂₀ 𝒞)) ∧
    (∀ 𝒜 : Set (Set κ.ord.ToType), Cardinal.mk 𝒜 < κ →
      (∀ A ∈ 𝒜, IsNonstationaryIn κ A) → IsNonstationaryIn κ (⋃₀ 𝒜)) ∧
    (∀ S A : Set κ.ord.ToType,
      IsStationaryIn κ S → IsBoundedIn κ.ord A → IsStationaryIn κ (S \ A)) := by
  classical
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hregular.aleph0_le
  have hcof : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType, hregular.cof_ord]
  have hcof_ne : Order.cof κ.ord.ToType ≠ Cardinal.aleph0 := by
    rw [hcof]
    exact huncountable.ne'
  have hInter : ∀ 𝒞 : Set (Set κ.ord.ToType), Cardinal.mk 𝒞 < κ →
      (∀ C ∈ 𝒞, IsClubIn κ C) → IsClubIn κ (⋂₀ 𝒞) := by
    intro 𝒞 hsmall hC
    apply (isClubIn_iff_isClub hregular.aleph0_le).mpr
    apply IsClub.sInter hcof_ne (by simpa [hcof] using hsmall)
    exact fun C hmem ↦ (isClubIn_iff_isClub hregular.aleph0_le).mp (hC C hmem)
  refine ⟨hInter, ?_, ?_⟩
  · intro 𝒜 hsmall hA
    choose C hC hdisj using fun A : 𝒜 ↦ hA A A.property
    have hI : IsClub (⋂ A : 𝒜, C A) :=
      IsClub.iInter hcof_ne (by simpa [hcof] using hsmall)
        (fun A ↦ (isClubIn_iff_isClub hregular.aleph0_le).mp (hC A))
    refine ⟨_, (isClubIn_iff_isClub hregular.aleph0_le).mpr hI, ?_⟩
    rw [Set.disjoint_left]
    intro x hx hxI
    obtain ⟨A, hmem, hxA⟩ := Set.mem_sUnion.mp hx
    exact Set.disjoint_left.mp (hdisj ⟨A, hmem⟩) hxA
      (Set.mem_iInter.mp hxI ⟨A, hmem⟩)
  · intro S A hS hA
    obtain ⟨b, hb⟩ := hA
    have htail : IsClub (Set.Ioi b) := by
      refine ⟨(isUpperSet_Ioi b).dirSupClosed, fun a ↦ ?_⟩
      obtain ⟨c, hc⟩ := exists_gt (max a b)
      exact ⟨c, (le_max_right a b).trans_lt hc, ((le_max_left a b).trans_lt hc).le⟩
    intro D hD
    have hDT : IsClubIn κ (D ∩ Set.Ioi b) :=
      (isClubIn_iff_isClub hregular.aleph0_le).mpr
        (((isClubIn_iff_isClub hregular.aleph0_le).mp hD).inter hcof_ne htail)
    obtain ⟨x, hxS, hxD, hxb⟩ := hS _ hDT
    exact ⟨x, ⟨hxS, fun hxA ↦ (not_le_of_gt hxb) (hb hxA)⟩, hxD⟩

end Paper
