import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Paper.Ordinal.ClubStationary

/-!
# The paper's club predicate and Mathlib's club predicate

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 4.2 and 4.6,
printed pages 22 and 24, and the definition of `IsClub` in
`Mathlib/SetTheory/Cardinal/Cofinality/Club.lean`.

An infinite initial ordinal has no greatest element, so strict unboundedness
and order cofinality agree. Both club predicates already use `DirSupClosed`.
-/

namespace Paper

universe u

/-- On an infinite initial ordinal the paper's club predicate agrees with Mathlib's.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 4.2 and 4.6,
printed pages 22 and 24, together with Mathlib's definition of `IsClub`.

Proof: Both predicates require the same closure property. A member strictly above
an arbitrary bound is also weakly above it, so strict unboundedness implies
cofinality. Conversely, an infinite initial ordinal has no greatest element.
Given `b`, choose `b' > b`, and use cofinality to obtain a club member `c ≥ b'`.
Then `c > b`, proving strict unboundedness. No regularity is needed.
-/
theorem isClubIn_iff_isClub {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {C : Set κ.ord.ToType} : IsClubIn κ C ↔ IsClub C := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  constructor
  · rintro ⟨hclosed, hunbounded⟩
    refine ⟨hclosed, fun b ↦ ?_⟩
    obtain ⟨c, hc, hbc⟩ := hunbounded b
    exact ⟨c, hc, hbc.le⟩
  · intro hC
    refine ⟨hC.dirSupClosed, fun b ↦ ?_⟩
    obtain ⟨b', hbb'⟩ := exists_gt b
    obtain ⟨c, hc, hb'c⟩ := hC.isCofinal b'
    exact ⟨c, hc, hbb'.trans_le hb'c⟩

end Paper
