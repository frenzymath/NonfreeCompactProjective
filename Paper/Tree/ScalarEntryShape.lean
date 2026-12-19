import Paper.Tree.NodeData
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# A scalar entry identifies the full terminal shape, its length and final value

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A scalar entry identifies the full terminal shape, its length and final value.
Source: Definition 3.3, p. 11.

Proof: roots and branches have no scalar entry. In a terminal the scalar case of
the entry function occurs exactly at its triple-list length; constructor
injectivity then identifies the scalar. -/
theorem RawNode.entry_scalar_iff {L : Set (Ordinal.{u})} (w : RawNode L)
    (n : ℕ) (a : Scalar L) : w.entry n = some (Sum.inr a) ↔
      ∃ ts : List (Triple L), ts.length = n ∧ w = .terminal ts a := by
  cases w with
  | root => simp [entry]
  | branch f => simp [entry]
  | terminal ts b =>
      by_cases hn : n < ts.length
      · simp [entry, hn]
        omega
      · by_cases he : n = ts.length
        · subst n
          simp [entry]
        · simp [entry, hn, he]
          omega

end Paper
