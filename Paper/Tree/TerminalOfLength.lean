import Paper.Tree.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Positive finite length characterizes the terminal node form

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Positive finite length characterizes the terminal node form.
Source: Definition 3.3, p. 11.

Proof: the root has length zero and a branch has length omega, neither of which is
n+1. For a terminal, injectivity of natural-number casts recovers its triple count. -/
theorem Tree.Node.terminal_of_length {L : Set (Ordinal.{u})} {I : Tree L}
    (w : I.Node) (n : ℕ) (h : w.length = ((n + 1 : ℕ) : Ordinal.{u})) :
    ∃ ts : List (Triple L), ∃ a : Scalar L, ts.length = n ∧ w.val = .terminal ts a := by
  rcases w with ⟨w, hw⟩
  cases w with
  | root =>
      have hn : (0 : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by
        exact_mod_cast Nat.succ_pos n
      exact (ne_of_lt hn h).elim
  | terminal ts a =>
      refine ⟨ts, a, ?_, rfl⟩
      have hnat : (ts.length + 1 : ℕ) = n + 1 := by
        apply Nat.cast_injective (R := Ordinal.{u})
        simpa [Tree.Node.length, RawNode.length] using h
      omega
  | branch f =>
      have hn := Ordinal.natCast_lt_omega0 (n + 1)
      exact (ne_of_lt hn h.symm).elim

end Paper
