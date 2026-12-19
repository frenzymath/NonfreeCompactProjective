import Paper.Tree.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Restriction leaves every strictly earlier entry unchanged

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Restriction leaves every strictly earlier entry unchanged.
Source: Definition 3.3, p. 11.

Proof: a terminal restriction that fixes the node is immediate; a genuine
restriction retains all earlier triples. For a branch, finite-list lookup in
its retained prefix is the original branch function. -/
theorem RawNode.restrict_entry_of_lt {L : Set (Ordinal.{u})} (w : RawNode L)
    (i j : ℕ) (hij : i < j) (m : Fin 3) : (w.restrict j m).entry i = w.entry i := by
  cases w with
  | root => rfl
  | terminal ts a =>
      by_cases hj : j < ts.length
      · have hi : i < ts.length := hij.trans hj
        simp [restrict, hj, entry, hi, List.length_take, hij, List.get_eq_getElem]
      · simp [restrict, hj]
  | branch f =>
      simp [restrict, entry, List.length_ofFn, hij, List.get_eq_getElem, List.getElem_ofFn]

end Paper
