import Paper.Tree.Basic

/-!
# Restriction of a nonroot remains nonroot

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Restriction of a nonroot remains nonroot.
Source: Definition 3.3, p. 11.

Proof: a restriction of a terminal is terminal, and a restriction of a branch is
terminal. The only other constructor is the excluded root. -/
theorem RawNode.restrict_ne_root {L : Set (Ordinal.{u})} {w : RawNode L}
    (hw : w ≠ .root) (i : ℕ) (m : Fin 3) : w.restrict i m ≠ .root := by
  cases w with
  | root => exact (hw rfl).elim
  | terminal ts a => simp [restrict]; split <;> simp
  | branch f => simp [restrict]

end Paper
