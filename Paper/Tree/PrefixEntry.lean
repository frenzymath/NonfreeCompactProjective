import Paper.Tree.NodeData
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The entries of a raw prefix are the original entries below its cutoff

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The entries of a raw prefix are the original entries below its cutoff.
Source: Definition 3.3, p. 11.

Proof: for a terminal, taking a list preserves precisely indices below the cutoff;
its mapped triple list and scalar singleton reproduce the entry definition. A
branch uses the same finite indexing function, and the root is empty. -/
theorem RawNode.getElem?_rawPrefix {L : Set (Ordinal.{u})} (w : RawNode L) (i j : ℕ) :
    (w.rawPrefix i)[j]? = if j < i then (w.entry j).map some else none := by
  cases w with
  | root => simp [rawPrefix, entry]
  | terminal ts a =>
      simp only [rawPrefix, List.getElem?_take]
      split
      · by_cases hj : j < ts.length
        · simp [entry, hj, List.getElem?_append, List.length_map]
        · by_cases he : j = ts.length
          · subst j
            simp [entry, List.length_map]
          · have hgt : ts.length < j := by omega
            have hsub : 0 < j - ts.length := by omega
            simp [entry, hj, he, List.getElem?_append, List.length_map, hsub.ne']
      · rfl
  | branch f => simp [rawPrefix, entry, List.getElem?_ofFn]

end Paper
