import Paper.Codes.Stage
import Paper.BooleanAlgebra.InsertionChainIndexFacts
import Paper.BooleanAlgebra.TermHomCompatibility

/-!
# Origins of dense elements and their stage codes

Source: Definition 7.11 and the first induction paragraph of Proposition 7.14,
printed pp. 49–52 of `literature/nonfree_tree_algebra_lecture.pdf`.

These facts apply to arbitrary restart intervals. They only use compatible
embeddings and the dense union at limits, not the tree interpretation of codes.
-/

namespace Paper

universe u v w x

/-- A zero insertion has no new element in the designated dense algebra.

Source: the idle branch of Definition 7.1, printed pp. 42–43, used in
Definition 7.11 and Proposition 7.14. Transport along the successor-stage
identification. The insertion is then the old algebra with its identity map
and its old dense subalgebra, which agrees with the designated source dense
subalgebra by hypothesis. -/
theorem InsertionChainStep.dense_preimage_of_zero {F : TestFamily.{u}}
    {S T : InsertionStage.{u}} {α : F.Index}
    {oldMap : BoundedLatticeHom S.Carrier T.Carrier}
    (step : InsertionChainStep S T α oldMap)
    (hold : step.parameters.oldDense = S.dense) (hzero : step.parameters.element = ⊥)
    (a : T.Carrier) (ha : a ∈ T.dense) :
    ∃ b : S.Carrier, b ∈ S.dense ∧ oldMap b = a := by
  rcases step with ⟨p, hstage, hmap⟩
  dsimp only at hold hzero
  subst T
  dsimp only at hmap
  subst oldMap
  revert a
  have hI : booleanInsertion p =
      { Carrier := S.Carrier
        completeBooleanAlgebra := inferInstance
        dense := p.oldDense
        old := BoundedLatticeHom.id S.Carrier
        inserted := fun _ ↦ ⊥ } := by
    unfold booleanInsertion
    exact dite_eq_left hzero
  rw [hI]
  intro a ha
  exact ⟨a, hold ▸ ha, rfl⟩

namespace InsertionChain

/-- Dense stage maps have the same identity law as the complete stage maps.
Source: the retention convention of Definition 7.11, pp. 49–50. -/
@[simp] theorem codeDenseMap_id {F : TestFamily.{u}} (C : InsertionChain F)
    {α : InsertionChainIndex F} (a : (C.stage α).dense) :
    C.codeDenseMap le_rfl a = a := by
  apply Subtype.ext
  exact congrArg (fun f ↦ f a.val) (C.embedding_id α)

/-- Dense stage maps compose without changing the underlying element.
Source: the retention convention of Definition 7.11, pp. 49–50. -/
theorem codeDenseMap_comp {F : TestFamily.{u}} (C : InsertionChain F)
    {α β γ : InsertionChainIndex F} (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (a : (C.stage α).dense) :
    C.codeDenseMap hβγ (C.codeDenseMap hαβ a) = C.codeDenseMap (hαβ.trans hβγ) a := by
  apply Subtype.ext
  exact (congrArg (fun f ↦ f a.val) (C.embedding_comp hαβ hβγ)).symm

/-- A term has the same zero test before and after a dense stage embedding.
Source: the embedding reduction in Proposition 7.14, printed p. 52.
Apply term/homomorphism compatibility to the underlying carrier and use
injectivity to reflect bottom. The subalgebra coercion is itself a homomorphism. -/
theorem codeDenseMap_eval_eq_bot_iff {F : TestFamily.{u}} (C : InsertionChain F)
    {α β : InsertionChainIndex F} (hαβ : α ≤ β) {ι : Type v}
    (a : ι → (C.stage α).dense) (t : BooleanTerm ι) :
    t.eval (fun i ↦ C.codeDenseMap hαβ (a i)) = ⊥ ↔ t.eval a = ⊥ := by
  have hα := t.eval_hom (C.stage α).dense.subtype a
  have hβ := t.eval_hom (C.stage β).dense.subtype
    (fun i ↦ C.codeDenseMap hαβ (a i))
  have hm := t.eval_hom (C.embedding hαβ) (fun i ↦ (a i).val)
  constructor
  · intro h
    apply Subtype.ext
    apply C.embedding_injective hαβ
    calc
      C.embedding hαβ (t.eval a).val =
          (t.eval (fun i ↦ C.codeDenseMap hαβ (a i))).val := by
        exact (congrArg (C.embedding hαβ) hα).trans (hm.trans hβ.symm)
      _ = C.embedding hαβ (⊥ : (C.stage α).dense).val := by
        rw [h]
        exact (map_bot _).symm
  · intro h
    apply Subtype.ext
    calc
      (t.eval (fun i ↦ C.codeDenseMap hαβ (a i))).val =
          C.embedding hαβ (t.eval a).val := by
        exact (congrArg (C.embedding hαβ) hα).trans (hm.trans hβ.symm) |>.symm
      _ = (⊥ : (C.stage β).dense).val := by rw [h]; exact map_bot _

/-- Every dense element in a restart interval is retained from its base or
from a genuinely new successor element.

Source: Definition 7.11 and the first induction paragraph of Proposition 7.14,
printed pp. 49–52.

Proof: induct over the stage index, separating zero, successors and limits.
At the base use the identity map. At a successor either the element is in the
old dense image, in which case apply induction and compose the maps, or it is
new and is its own witness. If the successor equals the restart, use the base
case instead. At a noninitial limit, the dense-union axiom supplies an earlier
dense representative. If that representative precedes the restart, transport
it to the restart. Otherwise apply induction at its stage. Composition recovers
the given element in both cases. This includes the final limit stage.
-/
theorem dense_origin {F : TestFamily.{u}} (C : InsertionChain F)
    (ζ β : InsertionChainIndex F) (hζβ : ζ ≤ β) (a : (C.stage β).dense) :
    (∃ b : (C.stage ζ).dense, C.codeDenseMap hζβ b = a) ∨
      ∃ (α : F.Index) (_hζα : ζ ≤ (α : InsertionChainIndex F))
        (hαβ : InsertionChainIndex.succ F α ≤ β)
        (b : (C.stage (InsertionChainIndex.succ F α)).dense),
        (¬ ∃ c : (C.stage (α : InsertionChainIndex F)).dense,
          C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) c = b) ∧
        C.codeDenseMap hαβ b = a := by
  classical
  induction β using InsertionChainIndex.induction F with
  | h0 =>
    have heq : ζ = ↑(InsertionChainIndex.zero F) :=
      le_antisymm hζβ (InsertionChainIndex.zero_le F ζ)
    subst ζ
    exact Or.inl ⟨a, C.codeDenseMap_id a⟩
  | hs α ih =>
    by_cases hζα : ζ ≤ (α : InsertionChainIndex F)
    · by_cases hold : ∃ b : (C.stage (α : InsertionChainIndex F)).dense,
          C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) b = a
      · obtain ⟨b, hb⟩ := hold
        rcases ih hζα b with ⟨c, hc⟩ | ⟨γ, hζγ, hγα, c, hnew, hc⟩
        · exact Or.inl ⟨c, (C.codeDenseMap_comp hζα (Order.le_succ _) c).symm.trans
            ((congrArg (C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F))) hc).trans hb)⟩
        · exact Or.inr ⟨γ, hζγ, hγα.trans (Order.le_succ _), c, hnew,
            (C.codeDenseMap_comp hγα (Order.le_succ _) c).symm.trans
              ((congrArg (C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F))) hc).trans hb)⟩
      · exact Or.inr ⟨α, hζα, le_rfl, a, hold, C.codeDenseMap_id a⟩
    · have heq : ζ = InsertionChainIndex.succ F α :=
        le_antisymm hζβ (Order.succ_le_of_lt (lt_of_not_ge hζα))
      subst ζ
      exact Or.inl ⟨a, C.codeDenseMap_id a⟩
  | hl β hlim ih =>
    obtain ⟨γ, hγβ, b, hb, heq⟩ := C.limit_union β hlim a.val a.property
    let b' : (C.stage γ).dense := ⟨b, hb⟩
    have hba : C.codeDenseMap hγβ.le b' = a := Subtype.ext heq
    by_cases hζγ : ζ ≤ γ
    · rcases ih γ hγβ hζγ b' with ⟨c, hc⟩ | ⟨α, hζα, hαγ, c, hnew, hc⟩
      · exact Or.inl ⟨c, by rw [← C.codeDenseMap_comp hζγ hγβ.le, hc, hba]⟩
      · exact Or.inr ⟨α, hζα, hαγ.trans hγβ.le, c, hnew,
          by rw [← C.codeDenseMap_comp hαγ hγβ.le, hc, hba]⟩
    · exact Or.inl ⟨C.codeDenseMap (le_of_not_ge hζγ) b',
        by rw [C.codeDenseMap_comp, hba]⟩

end InsertionChain

namespace StageCodeParameters

/-- A genuinely new dense successor element can occur only at a nonzero insertion.

Source: the idle-stage convention of Definition 7.11, pp. 49–50, in
Proposition 7.14. A zero insertion would have an old dense preimage by
`InsertionChainStep.dense_preimage_of_zero`, contradicting newness. -/
theorem element_ne_bot_of_new {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} (P : StageCodeParameters.{u, v, w} C J) {α : F.Index}
    (a : (C.stage (InsertionChainIndex.succ F α)).dense)
    (hnew : ¬ ∃ b : (C.stage (α : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) b = a) :
    (C.successor α).parameters.element ≠ ⊥ := by
  intro hzero
  obtain ⟨b, hb, heq⟩ := (C.successor α).dense_preimage_of_zero
    (P.oldDense_eq α) hzero a.val a.property
  exact hnew ⟨⟨b, hb⟩, Subtype.ext heq⟩

end StageCodeParameters

namespace StageCodeAssignment

/-- An element's final code is exactly its Base code or the code of its chosen
new-successor description, with a compatible dense representative at that origin.

Source: Definition 7.11 and Proposition 7.14, printed pp. 49–52.
Use `dense_origin`, then the retention equation followed by the appropriate
Base or successor equation. No tree assumptions enter this classification. -/
theorem origin {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {A : CodeAlphabet.{x}} {J₀ : Type*}
    {includeNode : J₀ → J} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (a : (C.stage β).dense) :
    (∃ b : (C.stage ζ).dense, C.codeDenseMap hζβ b = a ∧
      assignment.code β hζβ hβδ a = stageCodeBase includeNode (initialCode b)) ∨
      ∃ (α : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
        (hαβ : InsertionChainIndex.succ F α ≤ β)
        (b : (C.stage (InsertionChainIndex.succ F α)).dense)
        (hnew : ¬ ∃ c : (C.stage (α : InsertionChainIndex F)).dense,
          C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) c = b),
        C.codeDenseMap hαβ b = a ∧
        assignment.code β hζβ hβδ a =
          (assignment.description α hζα (hαβ.trans hβδ) b hnew).code
            (assignment.code (α : InsertionChainIndex F) hζα
              ((Order.le_succ (α : InsertionChainIndex F)).trans (hαβ.trans hβδ))) := by
  rcases C.dense_origin ζ β hζβ a with ⟨b, hb⟩ | ⟨α, hζα, hαβ, b, hnew, hb⟩
  · refine Or.inl ⟨b, hb, ?_⟩
    rw [← hb, assignment.retain ζ β le_rfl hζβ hβδ, assignment.base_code]
  · refine Or.inr ⟨α, hζα, hαβ, b, hnew, hb, ?_⟩
    rw [← hb]
    exact (assignment.retain _ β (hζα.trans (Order.le_succ _)) hαβ hβδ b).trans
      (assignment.successor_code α hζα (hαβ.trans hβδ) b hnew)

end StageCodeAssignment

end Paper
