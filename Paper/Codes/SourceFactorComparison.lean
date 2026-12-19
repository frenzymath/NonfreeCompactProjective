import Paper.Codes.SourceStage
import Paper.Tree.ShiftTypes
import Paper.Tree.CellTypeTransfer

/-! # Copied-factor tests for source-compatible stage parameters

Source: the copied-factor paragraph of Proposition 7.14, p. 52, using
Definitions 4.11 and 7.11 and Lemma 3.14, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.StageCodeSourceCompatibility

universe u v x y

set_option backward.isDefEq.respectTransparency false

variable {F : TestFamily.{u}} {C : InsertionChain F}
  {hlam : F.lam = Cardinals.lam.{u}} {ζ δ : InsertionChainIndex F}
  {H₀ H : Set (Ordinal.{u})}
  {hH₀ : H₀ ⊆ Set.Iio (Cardinals.lam.{u}).ord}
  {hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord}
  {includeNode : (stationaryTaggedSum H₀ hH₀).Node → (stationaryTaggedSum H hH).Node}
  {P : StageCodeParameters.{u, u + 1, y} C (stationaryTaggedSum H hH).Node}

/-- Removing the literal tag preserves the complete quantifier-free type.
Source: Definition 4.11 and Proposition 7.14, pp. 26–27 and 52.
Apply fixed-tag shift invariance to the node equivalence and use the
source-compatibility equation for the tagged-node map. -/
theorem taggedNode_qftp
    (source : StageCodeSourceCompatibility C hlam ζ δ H₀ H hH₀ hH includeNode P)
    (α : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
    (hαδ : InsertionChainIndex.succ F α ≤ δ)
    (hu : (C.successor α).parameters.element ≠ ⊥)
    {ι : Type v} (a : ι → P.Node α) :
    Tree.qftp (fun i ↦ source.nodeEquiv α (a i)) =
      Tree.qftp (fun i ↦ P.taggedNode α (a i)) := by
  let tag : H := ⟨(stageCodeSourceTag hlam α).val, source.activeTag_mem α hζα hαδ hu⟩
  have ht := TaggedSum.qftp_shift (Cardinals.lam.{u}).ord H tag
    (stageCodeTaggedNode H hH tag) (fun _ ↦ rfl)
    (fun i ↦ source.nodeEquiv α (a i))
  simpa only [Function.comp_def, source.taggedNode_eq α hζα hαδ hu] using ht

/-- Equal tagged node types transfer all finite signed factor products.

Source: Proposition 7.14, copied-factor paragraph, p. 52, and Lemma 3.14.
Proof: remove the two tags using `taggedNode_qftp`. Apply the tree-algebra
signed-product transfer to the subtype of selected slots, then remove the
finite-set attachment. Each source algebra equivalence preserves finite
meets, complements and zero, and identifies the designated generators.
The same proof includes empty filters, repeated nodes and opposite signs.
-/
theorem signedProduct_zero_iff
    (source : StageCodeSourceCompatibility C hlam ζ δ H₀ H hH₀ hH includeNode P)
    (α κ : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
    (hαδ : InsertionChainIndex.succ F α ≤ δ)
    (hζκ : ζ ≤ (κ : InsertionChainIndex F))
    (hκδ : InsertionChainIndex.succ F κ ≤ δ)
    (hu : (C.successor α).parameters.element ≠ ⊥)
    (hv : (C.successor κ).parameters.element ≠ ⊥)
    {ι : Type v} (a : ι → P.Node α) (b : ι → P.Node κ)
    (h : Tree.qftp (fun i ↦ P.taggedNode α (a i)) =
      Tree.qftp (fun i ↦ P.taggedNode κ (b i)))
    (slots : Finset ι) (eps : ι → Bool) :
    slots.inf (fun i ↦ if eps i then P.generator α (a i) else (P.generator α (a i))ᶜ) = ⊥ ↔
    slots.inf (fun i ↦ if eps i then P.generator κ (b i) else (P.generator κ (b i))ᶜ) = ⊥ := by
  classical
  have htype := (source.taggedNode_qftp α hζα hαδ hu a).trans
    (h.trans (source.taggedNode_qftp κ hζκ hκδ hv b).symm)
  have ht := Tree.signedProduct_zero_iff_of_qftp_eq
    (stageCodeSourceTree hlam α) (stageCodeSourceTree hlam κ)
    (fun i ↦ source.nodeEquiv α (a i)) (fun i ↦ source.nodeEquiv κ (b i)) htype
    (fun i : slots ↦ i.val) (fun i : slots ↦ eps i.val)
  rw [Finset.univ_eq_attach] at ht
  have ha := Finset.inf_attach slots (fun i ↦ if eps i then
    (stageCodeSourceTree hlam α).generator (source.nodeEquiv α (a i)) else
    ((stageCodeSourceTree hlam α).generator (source.nodeEquiv α (a i)))ᶜ)
  have hb := Finset.inf_attach slots (fun i ↦ if eps i then
    (stageCodeSourceTree hlam κ).generator (source.nodeEquiv κ (b i)) else
    ((stageCodeSourceTree hlam κ).generator (source.nodeEquiv κ (b i)))ᶜ)
  rw [ha, hb] at ht
  have hmap (γ : F.Index) (c : ι → P.Node γ) :
      source.algebraEquiv γ (slots.inf (fun i ↦ if eps i then
        (stageCodeSourceTree hlam γ).generator (source.nodeEquiv γ (c i)) else
        ((stageCodeSourceTree hlam γ).generator (source.nodeEquiv γ (c i)))ᶜ)) =
      slots.inf (fun i ↦ if eps i then P.generator γ (c i)
        else (P.generator γ (c i))ᶜ) := by
    rw [map_finset_inf]
    apply Finset.inf_congr rfl
    intro i hi
    dsimp only [Function.comp_apply]
    by_cases heps : eps i = true
    · rw [ite_eq_left heps, ite_eq_left heps]
      exact (source.generator_eq γ (c i)).symm
    · rw [ite_eq_right heps, ite_eq_right heps, map_compl', ← source.generator_eq]
  rw [← hmap α a, ← hmap κ b]
  have hzero (γ : F.Index) (z : (stageCodeSourceTree hlam γ).Algebra) :
      source.algebraEquiv γ z = ⊥ ↔ z = ⊥ := by
    constructor
    · intro hz
      exact (source.algebraEquiv γ).injective (hz.trans (map_bot _).symm)
    · rintro rfl
      exact map_bot _
  exact (hzero α _).trans (ht.trans (hzero κ _).symm)

end Paper.StageCodeSourceCompatibility
