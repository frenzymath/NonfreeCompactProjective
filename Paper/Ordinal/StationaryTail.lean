import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Stationary tails and deletion of bounded sets

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Example 4.7, page 24, and
the bounded-deletion consequence of Lemma 4.8 and its proof, page 25.

We use `κ.ord.ToType` for the ordinals below the initial ordinal of `κ`.
`Ordinal.ToType.mk` is the order isomorphism from `Set.Iio κ.ord` to this type,
so its internal order gives exactly the ordinal bounds in the paper. This also
keeps the ambient type in the same universe as the cardinal.
-/

namespace Paper

universe u

/-- Every strict tail of a stationary set in an uncountable regular cardinal is
stationary, and deleting any set bounded by the tail's endpoint preserves stationarity.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Example 4.7, page 24, and
Lemma 4.8, last consequence and final two sentences of its proof, page 25.

Proof: Identify `κ.ord.ToType` with the ordinals below `κ.ord` using
`Ordinal.ToType.mk`. Let `T = Set.Ioi b`. Given any `a < κ.ord`, the successor of
`max a b` is still below `κ.ord`, because an infinite initial ordinal is a limit
ordinal, and lies in `T` strictly above `a`. Thus `T` is unbounded. If a nonempty
subset `U` of `T` has a supremum `δ` below `κ.ord`, choose `u ∈ U`. Then
`b < u ≤ δ`, so `δ ∈ T`. Hence `T` is closed and is a club.

Regularity gives `κ.ord.cof = κ`, and `Ordinal.cof_toType` identifies this with
the order cofinality of `κ.ord.ToType`. Uncountability therefore makes that
cofinality different from `ℵ₀`. For any club `D`, the binary club-intersection
theorem `IsClub.inter` makes `D ∩ T` a club. Stationarity of `S` gives a point
in `S ∩ (D ∩ T)`, which is also in `(S ∩ T) ∩ D`. Since `D` was arbitrary,
`S ∩ T` is stationary. Finally, if `A ⊆ Set.Iic b`, a point strictly above `b`
cannot belong to `A`. Thus `S ∩ T ⊆ S \ A`, and every club meets `S \ A`
at the same witness, proving the second clause.

The first projection is the strict-tail assertion used in Lemma 4.9. The second
allows `A` to contain `b` itself; taking `A = Set.Iic b` deletes the entire
initial segment through `b`. The bound lies below `κ.ord` by its type.
-/
theorem stationary_tail {κ : Cardinal.{u}} (hκ : Cardinal.IsRegular κ)
    (hκ_uncountable : Cardinal.aleph0 < κ) {S : Set κ.ord.ToType}
    (hS : IsStationary S) (b : κ.ord.ToType) :
    IsStationary (S ∩ Set.Ioi b) ∧
      ∀ A : Set κ.ord.ToType, A ⊆ Set.Iic b → IsStationary (S \ A) := by
  have hcof : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType, hκ.cof_ord]
  have : Nonempty κ.ord.ToType := ⟨b⟩
  have : NoMaxOrder κ.ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).mp <| Order.one_lt_cof_iff.mp <| by
      rw [hcof]
      exact Cardinal.one_lt_aleph0.trans hκ_uncountable
  have htail : IsClub (Set.Ioi b) := by
    refine ⟨(isUpperSet_Ioi b).dirSupClosed, ?_⟩
    intro a
    obtain ⟨c, hc⟩ := exists_gt (max a b)
    exact ⟨c, (le_max_right a b).trans_lt hc, ((le_max_left a b).trans_lt hc).le⟩
  have hsTail : IsStationary (S ∩ Set.Ioi b) := by
    intro D hD
    have hcof_ne : Order.cof κ.ord.ToType ≠ Cardinal.aleph0 := by
      rw [hcof]
      exact hκ_uncountable.ne'
    obtain ⟨x, hxS, hxD, hxb⟩ := hS (hD.inter hcof_ne htail)
    exact ⟨x, ⟨hxS, hxb⟩, hxD⟩
  refine ⟨hsTail, fun A hA ↦ hsTail.mono ?_⟩
  intro x hx
  exact ⟨hx.1, fun hxA ↦ (not_le_of_gt (show b < x from hx.2)) (hA hxA)⟩

end Paper
