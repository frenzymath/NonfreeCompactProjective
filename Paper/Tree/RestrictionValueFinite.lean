import Paper.Tree.TripleLength
import Paper.Tree.RestrictionTestData
import Paper.Tree.RestrictionShape

/-!
# A normalized value of finite positive length n+1 equals the restriction of

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- A normalized value of finite positive length n+1 equals the restriction of
its starting node at n, with the same choice as its normalization index (or
choice zero for an unchanged value). Source: Definition 3.3 and Lemma 4.14, p. 30.

Proof: an unchanged value of that length is terminal with its final scalar at n,
so all restrictions there fix it. For an index (j,m), the length formula gives
n≤j. If n=j the claim is immediate. Otherwise the minimum length formula forces
the starting node to have length n+1. Both j and n are then scalar or missing
positions, so both restrictions fix the starting node. -/
theorem Node.restrictionValue_of_finite_length {L : Set (Ordinal.{u})} {I : Tree L}
    (w : I.Node) (s : RestrictionIndex) (n : ℕ)
    (hn : (w.restrictionValue s).length = (n + 1 : ℕ)) :
    w.restrictionValue s = w.restrict n ((s.map (fun p ↦ p.2)).getD 0) := by
  have fixes {j : ℕ} (hj : w.length ≤ ((j + 1 : ℕ) : Ordinal.{u})) (m : Fin 3) :
      w.restrict j m = w := by
    apply (Node.restrict_eq_self_iff w j m).mpr
    exact fun h ↦ (not_lt_of_ge hj) ((RawNode.exists_entry_triple_iff w.val j).mp h)
  cases s with
  | none => exact (fixes hn.le 0).symm
  | some p =>
      rcases p with ⟨j, m⟩
      change (w.restrict j m).length = (n + 1 : ℕ) at hn
      have hnj : n ≤ j := by
        have hh : ((n + 1 : ℕ) : Ordinal.{u}) ≤ ((j + 1 : ℕ) : Ordinal.{u}) := by
          rw [← hn, Node.restrict_length]
          exact min_le_right _ _
        have : n + 1 ≤ j + 1 := by exact_mod_cast hh
        omega
      by_cases he : n = j
      · subst j; rfl
      · have hlt : n < j := by omega
        have hwl : w.length = (n + 1 : ℕ) := by
          rw [Node.restrict_length] at hn
          by_contra hne
          have h : ((n + 1 : ℕ) : Ordinal.{u}) < w.length :=
            lt_of_le_of_ne (by rw [← hn]; exact min_le_left _ _) (Ne.symm hne)
          have hj : ((n + 1 : ℕ) : Ordinal.{u}) < ((j + 1 : ℕ) : Ordinal.{u}) := by
            exact_mod_cast Nat.add_lt_add_right hlt 1
          exact (lt_min h hj).ne hn.symm
        change w.restrict j m = w.restrict n m
        rw [fixes (hwl.le.trans (by exact_mod_cast Nat.add_le_add_right hnj 1)) m,
          fixes hwl.le m]

end Paper.Tree
