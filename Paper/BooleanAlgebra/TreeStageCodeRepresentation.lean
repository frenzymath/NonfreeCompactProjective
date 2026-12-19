import Targets.StageCodes
import Paper.Codes.FiniteCodeTransport
import Paper.Tree.StationarySumInclusionTypes

/-! # Finite ordinary representations on a chosen larger tag set

Source: Proposition 7.14 and the two applications in Proposition 7.21,
printed pp. 52 and 56–57 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v

/-- Stage codes may be read over any tagged sum containing the base and active tags.

Source: Proposition 7.14, p. 52, and Proposition 7.21, p. 56. Choose finite
forms of the base assignment, apply the actual existence-and-ordinariness
theorem for stage codes, and relabel the resulting finite codes by the literal
tagged-sum inclusion. The latter fixes the root and reflects the joint parameter
types, so ordinary representability transfers. The alphabet is enlarged only
by Definition 7.11 and stays in the original alphabet universe. -/
theorem exists_finite_ordinary_stage_codes_in
    {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (ζ δ : InsertionChainIndex F) (hζδ : ζ ≤ δ)
    (H₀ : Set (Ordinal.{u})) (hH₀ : H₀ ⊆ D.priorTags ζ)
    (A : CodeAlphabet.{v})
    (c : CodeRepresentation.Assignment
      (stationaryTaggedSum H₀ (hH₀.trans (D.priorTags_subset ζ))) A (C.stage ζ).dense)
    (hc : CodeRepresentation.IsOrdinary c) (hfin : ∀ a, (c a).IsFinite)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hTags : D.codeTags C H₀ ζ δ ⊆ H) :
    ∃ r : (C.stage δ).dense → FiniteCode (stageCodeAlphabet A)
        (stationaryTaggedSum H hH).Node,
      CodeRepresentation.IsOrdinary (fun a ↦ Code.finite (r a)) := by
  obtain ⟨r₀, hr₀⟩ := CodeRepresentation.exists_finite_form c hfin
  have hord₀ : CodeRepresentation.IsOrdinary (fun a ↦ Code.finite (r₀ a)) := by
    have he : (fun a ↦ Code.finite (r₀ a)) = c := funext hr₀
    rw [he]
    exact @hc
  obtain ⟨assignment, hord⟩ :=
    exists_ordinary_tree_stage_codes D C hC ζ δ hζδ H₀ hH₀ A r₀ hord₀
  let hT := D.codeTags_subset C H₀ (hH₀.trans (D.priorTags_subset ζ)) ζ δ
  let f := stationaryTaggedSumInclusion hT hH hTags
  refine ⟨fun a ↦ (assignment.code δ hζδ le_rfl a).relabel f, ?_⟩
  refine CodeRepresentation.ordinary_relabel_finite f
    (stationaryTaggedSumInclusion_root hT hH hTags) ?_ _ (@hord)
  intro ι x y h
  exact (stationaryTaggedSumInclusion_qftp hT hH hTags x).trans
    (h.trans (stationaryTaggedSumInclusion_qftp hT hH hTags y).symm)

end Paper
