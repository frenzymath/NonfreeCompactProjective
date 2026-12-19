import Paper.Tree.RestrictNonroot
import Paper.Tree.RestrictionTestData

/-!
# Every normalized restriction value of a nonroot is nonroot

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Every normalized restriction value of a nonroot is nonroot.
Source: the normalized-term and initial-segment paragraphs of Lemma 4.14, p. 29.

Proof: the unchanged value is nonroot by hypothesis; a single restriction is
nonroot by the explicit restriction constructor cases. -/
theorem Tree.Node.restrictionValue_ne_root {L : Set (Ordinal.{u})} {I : Tree L}
    {w : I.Node} (hw : w ≠ I.root) (s : Tree.RestrictionIndex) :
    w.restrictionValue s ≠ I.root := by
  have hw' : w.val ≠ .root := fun he ↦ hw (Subtype.ext he)
  cases s with
  | none => exact hw
  | some p =>
      intro he
      exact RawNode.restrict_ne_root hw' p.1 p.2 (congrArg Subtype.val he)

end Paper
