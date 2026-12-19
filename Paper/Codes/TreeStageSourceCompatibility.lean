import Paper.Codes.TreeStageMarkerPattern
import Paper.Codes.SourceStage
import Paper.Tree.StationarySumInclusionTypes

/-!
# Literal tree parameters satisfy the source compatibility interface

Source: Definition 7.11 and its context on pp. 49–50, with Definition 4.11,
pp. 26–27, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

noncomputable section

namespace Paper

universe u

set_option backward.isDefEq.respectTransparency false

/-- The literal tagged-sum inclusion is coordinatewise inclusion on raw nodes.
Source: Definition 4.11, pp. 26–27. In the nonroot branch its chosen summand
witness reconstructs the original node. Enlarging the ambient tag set commutes
with that witness's literal shift. The root branch fixes the root. -/
theorem stationaryTaggedSumInclusion_val
    {H K : Set (Ordinal.{u})}
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hK : K ⊆ Set.Iio (Cardinals.lam.{u}).ord) (hHK : H ⊆ K)
    (v : (stationaryTaggedSum H hH).Node) :
    (stationaryTaggedSumInclusion hH hK hHK v).val =
      v.val.mapLabels (TaggedSum.labelsInclusion (Cardinals.lam.{u}).ord hHK) := by
  classical
  unfold stationaryTaggedSumInclusion
  split
  · rename_i hx
    simp only [Tree.root]
    rw [hx]
    rfl
  · extract_lets hrep p hp xi
    change TaggedSum.shift _ K xi p.2 = _
    rw [← hp.2.2]
    exact (TaggedSum.mapLabels_shift _ hHK p.1 p.2).symm

/-- Including a tagged node retains its tag and its unshifted node.
Source: Definitions 4.11 and 7.11, pp. 26–27 and 49–50. Apply the raw inclusion
formula and commutation with the literal shift; membership proofs are irrelevant. -/
theorem stationaryTaggedSumInclusion_taggedNode
    {H K : Set (Ordinal.{u})}
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hK : K ⊆ Set.Iio (Cardinals.lam.{u}).ord) (hHK : H ⊆ K)
    (ξ : H) (η : (stationarySummands H hH ξ).Node) :
    stationaryTaggedSumInclusion hH hK hHK (stageCodeTaggedNode H hH ξ η) =
      stageCodeTaggedNode K hK ⟨ξ.val, hHK ξ.property⟩ η := by
  apply Subtype.ext
  rw [stationaryTaggedSumInclusion_val]
  exact TaggedSum.mapLabels_shift _ hHK ξ η.val

namespace InsertionTreeFamily

/-- Both source presentations name the identical stationary tree.
Source: the index convention of Definition 7.11, p. 49. Cancel the canonical
order isomorphism between small indices and bounded ordinal tags. -/
theorem sourceTree_eq_tree {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (α : F.Index) : stageCodeSourceTree D.cardinal_eq α = D.tree α := by
  change stationaryTree (Ordinal.ToType.mk
    ⟨(stageCodeSourceTag D.cardinal_eq α).val, (stageCodeSourceTag D.cardinal_eq α).property⟩) =
      stationaryTree (D.index α)
  have htag : (⟨(stageCodeSourceTag D.cardinal_eq α).val,
      (stageCodeSourceTag D.cardinal_eq α).property⟩ : Set.Iio (Cardinals.lam.{u}).ord) =
      (D.index α).toOrd := Subtype.ext rfl
  rw [htag, OrderIso.apply_symm_apply]

/-- The literal stage parameters meet every field of source compatibility.

Source: Section 7.4 and Definition 7.11, pp. 49–50. The old tags are earlier
than the restart by the prior-tag hypothesis. The literal inclusion fixes root,
retains every shifted summand node, and preserves all tuple types. The two
source-tree presentations are equal, so equality transport supplies node and
factor equivalences fixing the raw node and its generator. Every active tag is
present by the definition of codeTags; hence marker and generator maps use
their literal branches. No Boolean comparison theorem is used. -/
def sourceCompatibility {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (ζ δ : InsertionChainIndex F)
    (H₀ : Set (Ordinal.{u})) (hH₀ : H₀ ⊆ D.priorTags ζ) :
    let H := D.codeTags C H₀ ζ δ
    let hOld := hH₀.trans (D.priorTags_subset ζ)
    let hH := D.codeTags_subset C H₀ hOld ζ δ
    let includeNode := stationaryTaggedSumInclusion hOld hH
      (show H₀ ⊆ H from fun _ h ↦ Or.inl h)
    StageCodeSourceCompatibility C D.cardinal_eq ζ δ H₀ H hOld hH includeNode
      (D.codeParameters C hC H hH) := by
  classical
  dsimp only
  let H := D.codeTags C H₀ ζ δ
  have hOld := hH₀.trans (D.priorTags_subset ζ)
  have hH := D.codeTags_subset C H₀ hOld ζ δ
  let transport (T U : Tree (Set.Iio (Cardinals.lam.{u}).ord)) (h : T = U)
      (α : F.Index) (e : U.Algebra ≃o F.E α) :
      Σ nodes : U.Node ≃ T.Node, {alg : T.Algebra ≃o F.E α //
        (∀ η, (nodes η).val = η.val) ∧
        ∀ η, e (U.generator η) = alg (T.generator (nodes η))} := by
    subst U
    exact ⟨Equiv.refl _, e, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  let data (α : F.Index) := transport _ _ (D.sourceTree_eq_tree α) α (D.factorIso α)
  have hactive (α : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
      (hαδ : InsertionChainIndex.succ F α ≤ δ)
      (hpos : (C.successor α).parameters.element ≠ ⊥) : D.tag α ∈ H :=
    Or.inr ⟨α, hζα, hαδ, hpos, rfl⟩
  refine
    { oldTags_subset := fun _ h ↦ Or.inl h
      oldTags_lt := ?_
      include_root := stationaryTaggedSumInclusion_root ..
      include_tagged := fun ξ η ↦ stationaryTaggedSumInclusion_taggedNode _ _ _ ξ η
      include_types := ?_
      nodeEquiv := fun α ↦ (data α).1
      algebraEquiv := fun α ↦ (data α).2.val
      generator_eq := fun α η ↦ (data α).2.property.2 η
      activeTag_mem := hactive
      marker_eq := ?_
      taggedNode_eq := ?_ }
  · intro ξ hξ
    obtain ⟨α, hαζ, rfl⟩ := hH₀ hξ
    cases ζ with
    | none => exact (D.index α).toOrd.property
    | some β =>
      exact (D.tag_lt_tag_iff α β).mpr (WithTop.coe_lt_coe.mp hαζ)
  · intro n a b
    rw [stationaryTaggedSumInclusion_qftp hOld hH (fun _ h ↦ Or.inl h) a,
      stationaryTaggedSumInclusion_qftp hOld hH (fun _ h ↦ Or.inl h) b]
    rfl
  · intro α hζα hαδ hpos
    have htag : D.tag α ∈ D.codeTags C H₀ ζ δ := hactive α hζα hαδ hpos
    simp only [codeParameters, dite_eq_left htag]
    rfl
  · intro α hζα hαδ hpos η
    have htag : D.tag α ∈ D.codeTags C H₀ ζ δ := hactive α hζα hαδ hpos
    simp only [codeParameters, dite_eq_left htag]
    apply Subtype.ext
    change TaggedSum.shift _ H _ η.val = TaggedSum.shift _ H _ ((data α).1 η).val
    rw [(data α).2.property.1 η]
    rfl

end InsertionTreeFamily

end Paper
