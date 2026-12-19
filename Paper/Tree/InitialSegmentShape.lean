import Paper.Tree.Language
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Initial segments among tree nodes

Source: Definition 3.3, p. 11, and Lemma 4.14, pp. 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree.Node

universe u

/-- A proper initial segment that is itself a tree node can only be the root.
Source: the scalar-terminal convention of Definition 3.3, p. 11, used in the
mixed atomic checks of Lemma 4.14, pp. 29–30.

Proof: a terminal node ends with a scalar. A longer terminal node or a branch has
a triple at that position, so it cannot extend the terminal node. Two terminal
nodes of equal length and matching entries have equal lists and final scalars.
Two branches with matching entries have equal triple functions. The root has
length zero and is an initial segment of every node. -/
theorem isInitialSegment_iff_root_or_eq {L : Set (Ordinal.{u})} {I : Tree L}
    (v w : I.Node) : v.IsInitialSegment w ↔ v = I.root ∨ v = w := by
  constructor
  · rintro ⟨hlen, he⟩
    rcases v with ⟨v, hv⟩
    rcases w with ⟨w, hw⟩
    cases v with
    | root => exact Or.inl rfl
    | terminal ts a =>
        right
        apply Subtype.ext
        have hlast : (ts.length : Ordinal.{u}) < ((ts.length + 1 : ℕ) : Ordinal.{u}) := by
          exact_mod_cast Nat.lt_succ_self ts.length
        have hh := he ts.length hlast
        cases w with
        | root =>
            have : ¬ ((ts.length + 1 : ℕ) : Ordinal.{u}) ≤ 0 := by simp
            exact (this hlen).elim
        | branch f => simp [entry, RawNode.entry] at hh
        | terminal us b =>
            have hle : ts.length ≤ us.length := by
              have hh : ((ts.length + 1 : ℕ) : Ordinal.{u}) ≤ (us.length + 1 : ℕ) := hlen
              have : ts.length + 1 ≤ us.length + 1 := by exact_mod_cast hh
              omega
            have hlen' : ts.length = us.length := by
              by_contra hne
              have hlt : ts.length < us.length := lt_of_le_of_ne hle hne
              simp [entry, RawNode.entry, hlt] at hh
            have hab : a = b := by
              simpa [entry, RawNode.entry, hlen'] using hh
            have hts : ts = us := by
              apply List.ext_getElem hlen'
              intro i hi hj
              have hi' : (i : Ordinal.{u}) < ((ts.length + 1 : ℕ) : Ordinal.{u}) := by
                exact_mod_cast (Nat.lt_succ_of_lt hi)
              have hh := he i hi'
              simpa [entry, RawNode.entry, hi, hj] using hh
            exact congrArg₂ RawNode.terminal hts hab
    | branch f =>
        right
        apply Subtype.ext
        cases w with
        | root => exact (not_le_of_gt Ordinal.omega0_pos hlen).elim
        | terminal ts a =>
            have hh := he ts.length (Ordinal.natCast_lt_omega0 ts.length)
            simp [entry, RawNode.entry] at hh
        | branch g =>
            apply congrArg RawNode.branch
            funext i
            have hh := he i (Ordinal.natCast_lt_omega0 i)
            simpa [entry, RawNode.entry] using hh
  · rintro (rfl | rfl)
    · exact ⟨zero_le, fun i hi ↦ (not_lt_of_ge zero_le hi).elim⟩
    · exact ⟨le_rfl, fun _ _ ↦ rfl⟩

end Paper.Tree.Node
