import Paper.Codes.InitialOriginTransfer
import Paper.Codes.TreeStageSourceCompatibility
import Paper.Codes.SourceStageComparison
import Paper.Tree.CellTypeTransfer

/-!
# Ordinariness of stage codes with their source tree interpretation

Source: Proposition 7.14 and its proof, printed p. 52, of
`literature/nonfree_tree_algebra_lecture.pdf`.

This is the transfer step for codes whose factor generators, markers, and
tagged nodes have the literal meanings fixed in Section 7.4. The separate
assignment-existence theorem supplies the witness in the target proposition.
The former unrestricted `stage_codes_ordinary` theorem is not imported or used.
-/

namespace Paper

universe u v

/-- Every chosen stage-code assignment with the source interpretation is ordinary.

Source: Proposition 7.14 and its proof, p. 52.

Proof: replace an equation `p = q` by vanishing of `(p and not q) or (q and not p)`.
Compare two tuples with similar codes and induct on the number of distinct
marked stages outside their `Base` subcodes. Shapes identify all marker slots;
the literal markers' equality and length-one sibling order recover the same
ordered pattern of stages in the two joint types. At zero marked stages,
unwrap `Base`. The literal old-sum inclusion preserves and reflects all tree
tests, so the initial ordinary representation transfers the equation; injective
Boolean stage maps preserve and reflect it in the current stage.

Otherwise expand the inputs marked by the latest stage. A marker inside an
old-input or piece subcode belongs to an earlier stage, so the latest markers
are outer markers. The shapes give the same substituted term, ordered piece
labels, and copy labels on both sides. All involved nonzero insertion stages
belong to `codeTags`; hence these marker and generator slots use the literal
maps rather than their absent-tag fallback. Lemma 7.13 reduces vanishing to
the off-piece test and the old and copied-factor entries of the selected
rectangles. Corresponding old inputs and all used pieces have similar codes
by selection of positions in the original joint types, including repetitions.
Their last-stage marker has been removed, so induction transfers all old tests.
For each copied-factor entry, the literal shift preserves and reflects the
tree predicates. The factor order isomorphism identifies its generators with
the tree generators, and the signed-product cell test transfers its zero
status from the corresponding node type, including repeated or opposite-sign
nodes. The same rectangles therefore vanish. Lemma 7.13 gives agreement on the
original equation. Retention covers zero insertions and limits, and the same
argument works on every interval `zeta <= delta`.
-/
theorem tree_stage_codes_ordinary {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (ζ δ : InsertionChainIndex F) (hζδ : ζ ≤ δ)
    (H₀ : Set (Ordinal.{u})) (hH₀ : H₀ ⊆ D.priorTags ζ)
    (A : CodeAlphabet.{v})
    (initialCode : (C.stage ζ).dense →
      FiniteCode A (stationaryTaggedSum H₀ (hH₀.trans (D.priorTags_subset ζ))).Node)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a)))
    (assignment :
      let H := D.codeTags C H₀ ζ δ
      let hOld := hH₀.trans (D.priorTags_subset ζ)
      let hH := D.codeTags_subset C H₀ hOld ζ δ
      let includeNode := stationaryTaggedSumInclusion hOld hH
        (show H₀ ⊆ H from fun _ h ↦ Or.inl h)
      StageCodeAssignment C (D.codeParameters C hC H hH) A includeNode
        ζ δ hζδ initialCode) :
    CodeRepresentation.IsOrdinary
      (fun a : (C.stage δ).dense ↦
        Code.finite (assignment.code δ hζδ le_rfl a)) := by
  classical
  let source := D.sourceCompatibility C hC ζ δ H₀ hH₀
  apply (CodeRepresentation.isOrdinary_iff_zero_tests
    (fun a : (C.stage δ).dense ↦ Code.finite (assignment.code δ hζδ le_rfl a))).mpr
  intro n a b hsim t
  by_cases hbase : ∀ i, ∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζδ a₀ = a i
  · exact assignment.zero_iff_of_base_preimages hinitial source.include_root
      (fun a b h ↦ (source.include_types a b).mpr h)
      δ δ hζδ le_rfl hζδ le_rfl a b hsim hbase t
  · exact assignment.zero_iff_of_nonbase_sourceCompatible source hinitial
      δ δ hζδ le_rfl hζδ le_rfl a b hsim hbase t

end Paper
