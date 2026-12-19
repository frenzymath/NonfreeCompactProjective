import Paper.Codes.SourceStage
import Paper.Codes.StageOrigin
import Paper.Codes.StageMarkerOrder

/-!
# The literal marker of a positive origin

Source: Definition 7.11 and Proposition 7.14, printed pp. 49–52 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.StageCodeAssignment

universe u x y

variable {F : TestFamily.{u}} {C : InsertionChain F}
    {hlam : F.lam = Cardinals.lam.{u}}
    {H₀ H : Set (Ordinal.{u})}
    {hH₀ : H₀ ⊆ Set.Iio (Cardinals.lam.{u}).ord}
    {hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord}
    {A : CodeAlphabet.{x}}
    {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A (stationaryTaggedSum H₀ hH₀).Node}
    {includeNode : (stationaryTaggedSum H₀ hH₀).Node → (stationaryTaggedSum H hH).Node}
    {P : StageCodeParameters.{u, u + 1, y} C (stationaryTaggedSum H hH).Node}

/-- A nonbase element has a positive new successor origin with its literal
outside marker at address `[0]`.

Source: Definition 7.11 and the last-stage selection in Proposition 7.14,
pp. 49–52. Apply origin classification, exclude the base branch, and use the
description's insertion-code equation. Newness implies positivity, so source
compatibility identifies the marker with its literal tagged-sum node. -/
theorem positive_origin_marker
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (source : StageCodeSourceCompatibility C hlam ζ δ H₀ H hH₀ hH includeNode P)
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (a : (C.stage β).dense)
    (hnonbase : ¬ ∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζβ a₀ = a) :
    ∃ (α : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
      (hαβ : InsertionChainIndex.succ F α ≤ β)
      (a₀ : (C.stage (InsertionChainIndex.succ F α)).dense)
      (_hnew : ¬ ∃ z : (C.stage (α : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a₀)
      (hu : (C.successor α).parameters.element ≠ ⊥),
      C.codeDenseMap hαβ a₀ = a ∧
      (Code.finite (assignment.code β hζβ hβδ a)).parameterAt (0, false, [0]) =
        stageCodeMarker H hH
          ⟨(stageCodeSourceTag hlam α).val,
            source.activeTag_mem α hζα (hαβ.trans hβδ) hu⟩ := by
  rcases assignment.origin β hζβ hβδ a with ⟨a₀, ha₀, _⟩ |
    ⟨α, hζα, hαβ, a₀, hnew, hmap, hcode⟩
  · exact (hnonbase ⟨a₀, ha₀⟩).elim
  · have hu := P.element_ne_bot_of_new a₀ hnew
    refine ⟨α, hζα, hαβ, a₀, hnew, hu, hmap, ?_⟩
    rw [hcode, StageCodeDescription.code, stageCodeInsertion_marker_parameterAt,
      source.marker_eq α hζα (hαβ.trans hβδ) hu]

end Paper.StageCodeAssignment
