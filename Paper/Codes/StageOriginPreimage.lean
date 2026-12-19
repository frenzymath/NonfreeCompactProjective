import Paper.Codes.StageOrigin

/-!
# Preimage tests from a new successor origin

Source: Definition 7.11 and Proposition 7.14, printed pp. 49–52 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.InsertionChain

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An element new at a successor has a representative at an intermediate
stage exactly when that stage contains its origin successor.

Source: the retention convention in Definition 7.11, pp. 49–50. If the origin
successor precedes the intermediate stage, transport the representative there.
Otherwise that stage precedes the origin predecessor; composing its purported
representative to the origin and using injectivity contradicts newness. -/
theorem preimage_iff_of_new_origin {F : TestFamily.{u}} (C : InsertionChain F)
    {α : F.Index} {β θ : InsertionChainIndex F}
    (hαβ : InsertionChainIndex.succ F α ≤ β) (hθβ : θ ≤ β)
    (a : (C.stage (InsertionChainIndex.succ F α)).dense)
    (hnew : ¬ ∃ z : (C.stage (α : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a) :
    (∃ z : (C.stage θ).dense, C.codeDenseMap hθβ z = C.codeDenseMap hαβ a) ↔
      InsertionChainIndex.succ F α ≤ θ := by
  constructor
  · rintro ⟨z, hz⟩
    by_contra h
    have hθα : θ ≤ (α : InsertionChainIndex F) :=
      Order.le_of_lt_succ (lt_of_not_ge h)
    apply hnew
    refine ⟨C.codeDenseMap hθα z, ?_⟩
    apply Subtype.ext
    apply C.embedding_injective hαβ
    change (C.codeDenseMap hαβ
      (C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F))
        (C.codeDenseMap hθα z))).val = (C.codeDenseMap hαβ a).val
    simpa only [C.codeDenseMap_comp] using congrArg Subtype.val hz
  · intro hαθ
    exact ⟨C.codeDenseMap hαθ a, C.codeDenseMap_comp hαθ hθβ a⟩

end Paper.InsertionChain
