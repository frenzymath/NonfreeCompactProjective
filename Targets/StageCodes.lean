import Paper.Codes.StageAssignmentExistence
import Paper.Codes.TreeStageOrdinary

/-!
# Proposition 7.14: the stage codes are ordinary

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.14,
printed p. 52, with Definition 7.11 on pp. 49–50.

The conclusion supplies an assignment as well as its ordinary property. The
factor family is the source's actual tree-algebra family, and the code parameter
maps and old-sum inclusion are constructed from the literal tagged sums. The
bounds permit any initial segment and any restart with the stated earlier-tag
base representation. The frozen legacy statement is neither imported nor used.
-/

namespace Paper

universe u v

/-- An insertion chain has an ordinary finite stage-code representation of its dense algebra.

Source: Proposition 7.14, p. 52. `D` identifies exactly the tree factors and
their designated generators from Section 7.4, and `hC` spells out the insertion
agreements in Definitions 7.5–7.6. The base uses only tags below `zeta`. The
enlarged sum retains those tags and adds precisely the nonzero insertion
stages between `zeta` and `delta`. Its inclusion, markers, and tagged generator
nodes are the literal ordinal-block maps; none is an unconstrained input.

Proof: Definition 7.11's finite recursion supplies `StageCodeAssignment` by
`exists_stageCodeAssignment`. Proposition 7.14's induction on the ordered
marker stages, using the one-insertion zero test and the tree signed-cell test,
proves that this assignment is ordinary by `tree_stage_codes_ordinary`.
Both results apply to arbitrary `zeta <= delta`, giving the initial-segment
and restarted-chain variants, including the base-only interval.
-/
theorem exists_ordinary_tree_stage_codes {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (ζ δ : InsertionChainIndex F) (hζδ : ζ ≤ δ)
    (H₀ : Set (Ordinal.{u})) (hH₀ : H₀ ⊆ D.priorTags ζ)
    (A : CodeAlphabet.{v})
    (initialCode : (C.stage ζ).dense →
      FiniteCode A (stationaryTaggedSum H₀ (hH₀.trans (D.priorTags_subset ζ))).Node)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a))) :
    let H := D.codeTags C H₀ ζ δ
    let hOld := hH₀.trans (D.priorTags_subset ζ)
    let hH := D.codeTags_subset C H₀ hOld ζ δ
    let includeNode := stationaryTaggedSumInclusion hOld hH
      (show H₀ ⊆ H from fun _ h ↦ Or.inl h)
    ∃ assignment : StageCodeAssignment C (D.codeParameters C hC H hH) A includeNode
        ζ δ hζδ initialCode,
      CodeRepresentation.IsOrdinary
        (fun a : (C.stage δ).dense ↦
          Code.finite (assignment.code δ hζδ le_rfl a)) := by
  obtain ⟨assignment⟩ := exists_stageCodeAssignment C
    (D.codeParameters C hC (D.codeTags C H₀ ζ δ)
      (D.codeTags_subset C H₀ (hH₀.trans (D.priorTags_subset ζ)) ζ δ)) A
    (stationaryTaggedSumInclusion (hH₀.trans (D.priorTags_subset ζ))
      (D.codeTags_subset C H₀ (hH₀.trans (D.priorTags_subset ζ)) ζ δ)
      (show H₀ ⊆ D.codeTags C H₀ ζ δ from fun _ h ↦ Or.inl h))
    ζ δ hζδ initialCode
  exact ⟨assignment,
    tree_stage_codes_ordinary D C hC ζ δ hζδ H₀ hH₀ A initialCode hinitial assignment⟩

end Paper
