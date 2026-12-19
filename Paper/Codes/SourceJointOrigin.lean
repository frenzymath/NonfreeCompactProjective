import Paper.Codes.SourceTagOrder
import Paper.Codes.StageOriginPreimage
import Paper.Codes.SourceOriginMarker
import Paper.Codes.StageBaseTuples

/-!
# Corresponding last origins of similar stage-code tuples

Source: Definition 7.11 and the last-stage selection in Proposition 7.14,
printed pp. 49–52 of `literature/nonfree_tree_algebra_lecture.pdf`.

Only outside origins are needed: every old subcode already belongs to the
predecessor of its outside origin. This permits well-founded induction on the
first current stage instead of counting all internal marker occurrences.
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

set_option backward.isDefEq.respectTransparency false in
/-- Similar nonbase tuples have corresponding last outside origins. Both tuples
can be represented at these successor stages, at least one input is new on
each side, and the old-input positions agree.

Source: the last-stage selection and old-input paragraphs in Proposition 7.14,
p. 52. Classify each nonbase position by its new successor origin. Select the
outside marker at every such position. Similarity gives equal types of these
literal markers, and hence identical order patterns. Choose a common maximum.
Every base position and every smaller origin transports to its predecessor;
each maximal origin transports to its successor. A position has an old
preimage exactly when its origin is strictly smaller than the maximum, by
injectivity and newness. Order reflection gives the same partition on both
sides, and the maximum position is new on both sides. -/
theorem exists_common_last_origin
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (source : StageCodeSourceCompatibility C hlam ζ δ H₀ H hH₀ hH includeNode P)
    (β γ : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (hζγ : ζ ≤ γ) (hγδ : γ ≤ δ)
    {n : ℕ} (a : Fin n → (C.stage β).dense) (b : Fin n → (C.stage γ).dense)
    (hsim : CodeTupleSimilarFin
      (fun i ↦ Code.finite (assignment.code β hζβ hβδ (a i)))
      (fun i ↦ Code.finite (assignment.code γ hζγ hγδ (b i))))
    (hnonbase : ¬ ∀ i, ∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζβ a₀ = a i) :
    ∃ (α κ : F.Index) (_hζα : ζ ≤ (α : InsertionChainIndex F))
      (hαβ : InsertionChainIndex.succ F α ≤ β)
      (_hζκ : ζ ≤ (κ : InsertionChainIndex F))
      (hκγ : InsertionChainIndex.succ F κ ≤ γ)
      (a' : Fin n → (C.stage (InsertionChainIndex.succ F α)).dense)
      (b' : Fin n → (C.stage (InsertionChainIndex.succ F κ)).dense),
      (∀ i, C.codeDenseMap hαβ (a' i) = a i) ∧
      (∀ i, C.codeDenseMap hκγ (b' i) = b i) ∧
      (∃ i, ¬ ∃ z : (C.stage (α : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a' i) ∧
      (∃ i, ¬ ∃ z : (C.stage (κ : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (κ : InsertionChainIndex F)) z = b' i) ∧
      (∀ i, (∃ z : (C.stage (α : InsertionChainIndex F)).dense,
          C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a' i) ↔
        ∃ z : (C.stage (κ : InsertionChainIndex F)).dense,
          C.codeDenseMap (Order.le_succ (κ : InsertionChainIndex F)) z = b' i) := by
  classical
  let S := {i : Fin n // ¬ ∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζβ a₀ = a i}
  have hbase (i : Fin n) := assignment.base_preimage_iff_of_shape_eq
    β γ hζβ hβδ hζγ hγδ (a i) (b i) (CodeShape.finite.inj (hsim.1 i))
  have haorigin (i : S) := assignment.positive_origin_marker source
    β hζβ hβδ (a i.val) i.property
  have hborigin (i : S) := assignment.positive_origin_marker source
    γ hζγ hγδ (b i.val) (fun h ↦ i.property ((hbase i.val).mpr h))
  choose α hζα hαβ a₀ hnewa hua hma hca using haorigin
  choose κ hζκ hκγ b₀ hnewb hub hmb hcb using hborigin
  let tagsA (i : S) : H := ⟨(stageCodeSourceTag hlam (α i)).val,
    source.activeTag_mem (α i) (hζα i) ((hαβ i).trans hβδ) (hua i)⟩
  let tagsB (i : S) : H := ⟨(stageCodeSourceTag hlam (κ i)).val,
    source.activeTag_mem (κ i) (hζκ i) ((hκγ i).trans hγδ) (hub i)⟩
  have hmarkers : Tree.qftp (fun i ↦ stageCodeMarker H hH (tagsA i)) =
      Tree.qftp (fun i ↦ stageCodeMarker H hH (tagsB i)) := by
    have hh := hsim.qftp_selected_parameters (fun i : S ↦ (i.val, (0, false, [0])))
    simpa only [hca, hcb] using hh
  have : Nonempty S := by
    obtain ⟨i, hi⟩ := not_forall.mp hnonbase
    exact ⟨⟨i, hi⟩⟩
  obtain ⟨k, hmaxa, hmaxb⟩ := stageCodeMarker_exists_common_maximal_slot H hH
    tagsA tagsB hmarkers
  have hαmax (i : S) : α i ≤ α k :=
    (stageCodeSourceTag_le_iff hlam (α i) (α k)).mp (hmaxa i)
  have hκmax (i : S) : κ i ≤ κ k :=
    (stageCodeSourceTag_le_iff hlam (κ i) (κ k)).mp (hmaxb i)
  have horder (i j : S) : α i < α j ↔ κ i < κ j := by
    have hh := (stageCodeMarker_pattern_of_qftp H hH tagsA tagsB hmarkers).2 i j
    have ha := stageCodeSourceTag_le_iff hlam (α j) (α i)
    have hb := stageCodeSourceTag_le_iff hlam (κ j) (κ i)
    simpa only [tagsA, tagsB, lt_iff_not_ge, ha, hb] using hh
  have hprea (i : Fin n) : ∃ z : (C.stage (InsertionChainIndex.succ F (α k))).dense,
      C.codeDenseMap (hαβ k) z = a i := by
    by_cases hi : ∃ z : (C.stage ζ).dense, C.codeDenseMap hζβ z = a i
    · obtain ⟨z, hz⟩ := hi
      exact ⟨C.codeDenseMap ((hζα k).trans (Order.le_succ _)) z,
        (C.codeDenseMap_comp _ _ z).trans hz⟩
    · let j : S := ⟨i, hi⟩
      have hj : InsertionChainIndex.succ F (α j) ≤ InsertionChainIndex.succ F (α k) :=
        Order.succ_le_succ (WithTop.coe_le_coe.mpr (hαmax j))
      exact ⟨C.codeDenseMap hj (a₀ j), (C.codeDenseMap_comp _ _ _).trans (hma j)⟩
  have hpreb (i : Fin n) : ∃ z : (C.stage (InsertionChainIndex.succ F (κ k))).dense,
      C.codeDenseMap (hκγ k) z = b i := by
    by_cases hi : ∃ z : (C.stage ζ).dense, C.codeDenseMap hζβ z = a i
    · obtain ⟨z, hz⟩ := (hbase i).mp hi
      exact ⟨C.codeDenseMap ((hζκ k).trans (Order.le_succ _)) z,
        (C.codeDenseMap_comp _ _ z).trans hz⟩
    · let j : S := ⟨i, hi⟩
      have hj : InsertionChainIndex.succ F (κ j) ≤ InsertionChainIndex.succ F (κ k) :=
        Order.succ_le_succ (WithTop.coe_le_coe.mpr (hκmax j))
      exact ⟨C.codeDenseMap hj (b₀ j), (C.codeDenseMap_comp _ _ _).trans (hmb j)⟩
  choose a' hma' using hprea
  choose b' hmb' using hpreb
  have hpa (i : Fin n) : (∃ z : (C.stage (α k : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (α k : InsertionChainIndex F)) z = a' i) ↔
      ∃ z : (C.stage (α k : InsertionChainIndex F)).dense,
        C.codeDenseMap ((Order.le_succ _).trans (hαβ k)) z = a i := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (C.codeDenseMap_comp (Order.le_succ _) (hαβ k) z).symm.trans
        ((congrArg (C.codeDenseMap (hαβ k)) hz).trans (hma' i))⟩
    · rintro ⟨z, hz⟩
      refine ⟨z, Subtype.ext (C.embedding_injective (hαβ k) ?_)⟩
      change (C.codeDenseMap (hαβ k) (C.codeDenseMap (Order.le_succ _) z)).val =
        (C.codeDenseMap (hαβ k) (a' i)).val
      rw [C.codeDenseMap_comp, hz, hma']
  have hpb (i : Fin n) : (∃ z : (C.stage (κ k : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (κ k : InsertionChainIndex F)) z = b' i) ↔
      ∃ z : (C.stage (κ k : InsertionChainIndex F)).dense,
        C.codeDenseMap ((Order.le_succ _).trans (hκγ k)) z = b i := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, (C.codeDenseMap_comp (Order.le_succ _) (hκγ k) z).symm.trans
        ((congrArg (C.codeDenseMap (hκγ k)) hz).trans (hmb' i))⟩
    · rintro ⟨z, hz⟩
      refine ⟨z, Subtype.ext (C.embedding_injective (hκγ k) ?_)⟩
      change (C.codeDenseMap (hκγ k) (C.codeDenseMap (Order.le_succ _) z)).val =
        (C.codeDenseMap (hκγ k) (b' i)).val
      rw [C.codeDenseMap_comp, hz, hmb']
  have htesta (i : S) : (∃ z : (C.stage (α k : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (α k : InsertionChainIndex F)) z = a' i.val) ↔
      α i < α k := by
    rw [hpa, ← hma i, C.preimage_iff_of_new_origin (hαβ i) _ (a₀ i) (hnewa i)]
    exact (Order.succ_le_iff_of_not_isMax (not_isMax_of_lt (WithTop.coe_lt_top (α i)))).trans
      WithTop.coe_lt_coe
  have htestb (i : S) : (∃ z : (C.stage (κ k : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (κ k : InsertionChainIndex F)) z = b' i.val) ↔
      κ i < κ k := by
    rw [hpb, ← hmb i, C.preimage_iff_of_new_origin (hκγ i) _ (b₀ i) (hnewb i)]
    exact (Order.succ_le_iff_of_not_isMax (not_isMax_of_lt (WithTop.coe_lt_top (κ i)))).trans
      WithTop.coe_lt_coe
  refine ⟨α k, κ k, hζα k, hαβ k, hζκ k, hκγ k, a', b', hma', hmb',
    ⟨k.val, fun h ↦ lt_irrefl _ ((htesta k).mp h)⟩,
    ⟨k.val, fun h ↦ lt_irrefl _ ((htestb k).mp h)⟩, ?_⟩
  intro i
  by_cases hi : ∃ z : (C.stage ζ).dense, C.codeDenseMap hζβ z = a i
  · rw [hpa, hpb]
    obtain ⟨z, hz⟩ := hi
    obtain ⟨w, hw⟩ := (hbase i).mp ⟨z, hz⟩
    exact iff_of_true
      ⟨C.codeDenseMap (hζα k) z, (C.codeDenseMap_comp _ _ z).trans hz⟩
      ⟨C.codeDenseMap (hζκ k) w, (C.codeDenseMap_comp _ _ w).trans hw⟩
  · let j : S := ⟨i, hi⟩
    exact (htesta j).trans ((horder j k).trans (htestb j).symm)

end Paper.StageCodeAssignment
