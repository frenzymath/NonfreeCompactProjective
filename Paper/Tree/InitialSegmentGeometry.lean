import Paper.Tree.CompletePrefixRecovery
import Paper.Tree.Language

/-!
# The root is the only possible proper initial segment of a node

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The root is the only possible proper initial segment of a node.
Source: the initial-segment paragraph of Lemma 4.14, p. 29.

Proof: a terminal initial segment includes its final scalar. Entry agreement
through that scalar forces the other node to be that same terminal. A branch
can be an initial segment only of another branch, and agreement at every finite
position identifies the two branch functions. The root is an initial segment
of every node, and each node is an initial segment of itself. -/
theorem Tree.Node.isInitialSegment_iff {L : Set (Ordinal.{u})} {I : Tree L}
    (v w : I.Node) : v.IsInitialSegment w ↔ v = I.root ∨ v = w := by
  constructor
  · rintro ⟨hl, he⟩
    rcases v with ⟨v, hv⟩
    cases v with
    | root => exact Or.inl (Subtype.ext rfl)
    | terminal ts a =>
        right
        apply Subtype.ext
        apply RawNode.eq_of_rawPrefix_eq_of_length_le (by simp) (ts.length + 1) le_rfl
        apply (RawNode.rawPrefix_eq_iff _ _ _).mpr
        intro j hj
        apply he j
        change (j : Ordinal.{u}) < ((ts.length + 1 : ℕ) : Ordinal.{u})
        exact_mod_cast hj
    | branch f =>
        right
        apply Subtype.ext
        rcases w with ⟨w, hw⟩
        cases w with
        | root =>
            exact (Ordinal.omega0_pos.not_ge hl).elim
        | terminal ts a =>
            exact ((Ordinal.natCast_lt_omega0 (ts.length + 1)).not_ge hl).elim
        | branch g =>
            have hfg : f = g := by
              funext n
              have hn := he n (Ordinal.natCast_lt_omega0 n)
              simpa [Tree.Node.entry, RawNode.entry] using hn
            exact congrArg RawNode.branch hfg
  · rintro (rfl | rfl)
    · exact ⟨zero_le, fun i hi ↦ (not_lt_zero hi).elim⟩
    · exact ⟨le_rfl, fun _ _ ↦ rfl⟩

end Paper
