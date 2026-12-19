import Paper.Tree.NodeData
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# A node is an actual triple at n exactly when its length exceeds n+1

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A node is an actual triple at n exactly when its length exceeds n+1.
Source: Definition 3.3, p. 11.

Proof: roots have no triple; terminals have a triple exactly below their triple
count; branches have a triple everywhere and length omega. Finite ordinal
comparison reduces the terminal claim to the corresponding natural inequality. -/
theorem RawNode.exists_entry_triple_iff {L : Set (Ordinal.{u})} (w : RawNode L) (n : ℕ) :
    (∃ t : Triple L, w.entry n = some (Sum.inl t)) ↔
      ((n + 1 : ℕ) : Ordinal.{u}) < w.length := by
  cases w with
  | root => simp [entry, length]
  | terminal ts a =>
      by_cases hn : n < ts.length
      · simp [entry, hn, length]
      · simp [entry, hn, length]
  | branch f =>
      constructor
      · intro _; exact Ordinal.natCast_lt_omega0 (n + 1)
      · intro _; exact ⟨f n, rfl⟩

end Paper
