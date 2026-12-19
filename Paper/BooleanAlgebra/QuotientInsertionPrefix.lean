import Paper.BooleanAlgebra.QuotientInsertionHistory
import Paper.BooleanAlgebra.InsertionChainIndexFacts
import Paper.BooleanAlgebra.CompletionExtension

/-!
# Closed prefixes of the simultaneous quotient recursion

Source: Definition 7.6 and the recursion in Theorem 8.2, printed pp. 46--49 and 61--62
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- A coherent quotient insertion diagram through a specified closed stage. All its carriers
and maps are actual data. Completeness of the maps is retained for the next limit stage.
Source: Definition 7.6 and Theorem 8.2, pp. 46--49 and 61--62. -/
structure QuotientInsertionPrefix (F : TestFamily.{u}) (Q : Type v)
    [CompleteBooleanAlgebra Q] (δ : InsertionChainIndex F) where
  stage : Set.Iic δ → InsertionStage.{u}
  stage_ccc : ∀ α, BooleanAlgebra.IsCCC (stage α).Carrier
  stage_dense : ∀ α, IsOrderDense ((stage α).dense : Set (stage α).Carrier)
  size : ∀ α, Cardinal.mk (stage α).Carrier ≤ F.lam
  embedding : ∀ {α β : Set.Iic δ}, α ≤ β →
    BoundedLatticeHom (stage α).Carrier (stage β).Carrier
  embedding_complete : ∀ {α β} (h : α ≤ β),
    BooleanAlgebra.IsJoinPreservingEmbedding (embedding h)
  embedding_id : ∀ α, embedding (le_refl α) = BoundedLatticeHom.id (stage α).Carrier
  embedding_comp : ∀ {α β γ} (hab : α ≤ β) (hbc : β ≤ γ),
    embedding (hab.trans hbc) = (embedding hbc).comp (embedding hab)
  embedding_dense : ∀ {α β} (h : α ≤ β) (a : (stage α).Carrier),
    a ∈ (stage α).dense → embedding h a ∈ (stage β).dense
  quotient : ∀ α, BoundedLatticeHom (stage α).Carrier Q
  quotient_comp : ∀ {α β} (h : α ≤ β), (quotient β).comp (embedding h) = quotient α
  successor : ∀ (γ : F.Index) (hγ : InsertionChainIndex.succ F γ ≤ δ),
    InsertionChainStep
      (stage ⟨γ, (Order.le_succ (γ : InsertionChainIndex F)).trans hγ⟩)
      (stage ⟨InsertionChainIndex.succ F γ, hγ⟩) γ (embedding (Order.le_succ (γ : InsertionChainIndex F)))
  limit_union : ∀ (β : Set.Iic δ), Order.IsSuccLimit β.val →
    ∀ a : (stage β).Carrier, a ∈ (stage β).dense →
      ∃ (α : Set.Iic δ) (hα : α < β) (x : (stage α).Carrier),
        x ∈ (stage α).dense ∧ embedding hα.le x = a

namespace QuotientInsertionPrefix

variable {F : TestFamily.{u}} {Q : Type v} [CompleteBooleanAlgebra Q]
  {δ ε ζ : InsertionChainIndex F}

/-- The local history obtained by looking only through a proper stage of a closed prefix.
Source: the local rule in the successor paragraph of Theorem 8.2, pp. 61--62. -/
def history (P : QuotientInsertionPrefix F Q δ) (γ : F.Index)
    (hγ : (γ : InsertionChainIndex F) ≤ δ) : QuotientInsertionHistory F Q γ where
  stage := fun α ↦ P.stage ⟨α.val, α.property.trans hγ⟩
  embedding := fun {α β} h ↦ P.embedding
    (α := ⟨α.val, α.property.trans hγ⟩) (β := ⟨β.val, β.property.trans hγ⟩) h
  size := fun α ↦ P.size ⟨α.val, α.property.trans hγ⟩
  quotient := P.quotient ⟨γ, hγ⟩

/-- Restrict a closed prefix without changing any earlier data.
Source: the retention of earlier stages in Definition 7.6, pp. 46--49. -/
def restrict (P : QuotientInsertionPrefix F Q δ) (h : ε ≤ δ) :
    QuotientInsertionPrefix F Q ε where
  stage := fun α ↦ P.stage ⟨α.val, α.property.trans h⟩
  stage_ccc := fun α ↦ P.stage_ccc ⟨α.val, α.property.trans h⟩
  stage_dense := fun α ↦ P.stage_dense ⟨α.val, α.property.trans h⟩
  size := fun α ↦ P.size ⟨α.val, α.property.trans h⟩
  embedding := fun {α β} hαβ ↦ P.embedding
    (α := ⟨α.val, α.property.trans h⟩) (β := ⟨β.val, β.property.trans h⟩) hαβ
  embedding_complete := fun hαβ ↦ P.embedding_complete hαβ
  embedding_id := fun α ↦ P.embedding_id ⟨α.val, α.property.trans h⟩
  embedding_comp := fun hab hbc ↦ P.embedding_comp hab hbc
  embedding_dense := fun hab a ha ↦ P.embedding_dense hab a ha
  quotient := fun α ↦ P.quotient ⟨α.val, α.property.trans h⟩
  quotient_comp := fun hab ↦ P.quotient_comp hab
  successor := fun γ hγ ↦ P.successor γ (hγ.trans h)
  limit_union := by
    intro β hβ a ha
    obtain ⟨α, hα, x, hx, heq⟩ := P.limit_union ⟨β.val, β.property.trans h⟩ hβ a ha
    exact ⟨⟨α.val, (show α.val ≤ β.val from hα.le).trans β.property⟩, hα, x, hx, heq⟩

/-- Nested restriction is direct restriction, including the actual insertion parameters.
Source: retention of earlier data in Definition 7.6, pp. 46--49.
Proof: all data fields have identical projections; all remaining fields are propositions. -/
theorem restrict_restrict (P : QuotientInsertionPrefix F Q δ) (h : ε ≤ δ) (k : ζ ≤ ε) :
    (P.restrict h).restrict k = P.restrict (k.trans h) := by
  rfl

/-- Restriction to the same endpoint changes no data.
Source: Definition 7.6, pp. 46--49. Proof: structure eta and proof irrelevance. -/
theorem restrict_self (P : QuotientInsertionPrefix F Q δ) : P.restrict le_rfl = P := by
  cases P
  rfl

/-- Restriction retains exactly the local history seen by the point-selection rule.
Source: Theorem 8.2, pp. 61--62. Proof: all four history fields agree definitionally,
including the dependent stage carriers; size proofs are irrelevant. -/
theorem restrict_history (P : QuotientInsertionPrefix F Q δ) (h : ε ≤ δ)
    (γ : F.Index) (hγ : (γ : InsertionChainIndex F) ≤ ε) :
    (P.restrict h).history γ hγ = P.history γ (hγ.trans h) := rfl

/-- A prefix satisfies the chosen seed, factor maps, and arbitrary local killed-point rule.
Source: the three stages of the recursion in Theorem 8.2, pp. 61--62. -/
def Follows (P : QuotientInsertionPrefix F Q δ) (S : InsertionStage.{u})
    (q0 : BoundedLatticeHom S.Carrier Q)
    (iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q)
    (point : ∀ γ : F.Index, (H : QuotientInsertionHistory F Q γ) →
      (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier) : Prop :=
  P.stage ⟨InsertionChainIndex.zero F, InsertionChainIndex.zero_le F δ⟩ = S ∧
  (∃ e0 : S.Carrier ≃o
      (P.stage ⟨InsertionChainIndex.zero F, InsertionChainIndex.zero_le F δ⟩).Carrier,
    ∀ x, P.quotient ⟨InsertionChainIndex.zero F, InsertionChainIndex.zero_le F δ⟩ (e0 x) =
      q0 x) ∧
  (∀ (γ : F.Index) (hγ : InsertionChainIndex.succ F γ ≤ δ),
    ∃ g : BoundedLatticeHom (F.G γ)
        (P.stage ⟨InsertionChainIndex.succ F γ, hγ⟩).Carrier,
      (P.quotient ⟨InsertionChainIndex.succ F γ, hγ⟩).comp g = iota γ) ∧
  ∀ (γ : F.Index) (hγ : InsertionChainIndex.succ F γ ≤ δ),
    (P.successor γ hγ).parameters.element =
      (point γ (P.history γ ((Order.le_succ _).trans hγ)))ᶜ

/-- Every restricted prefix follows the same seed, factor maps and local rule.
Source: retention of earlier stages in Theorem 8.2, pp. 61--62.
Proof: restrict each condition; the local histories agree definitionally. -/
theorem Follows.restrict {P : QuotientInsertionPrefix F Q δ}
    {S : InsertionStage.{u}} {q0 : BoundedLatticeHom S.Carrier Q}
    {iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q}
    {point : ∀ γ : F.Index, (H : QuotientInsertionHistory F Q γ) →
      (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier}
    (hP : P.Follows S q0 iota point) (h : ε ≤ δ) :
    (P.restrict h).Follows S q0 iota point := by
  exact ⟨hP.1, hP.2.1, fun γ hγ ↦ hP.2.2.1 γ (hγ.trans h),
    fun γ hγ ↦ hP.2.2.2 γ (hγ.trans h)⟩

/-- A prefix through the last index supplies the full insertion chain.
Source: Definition 7.6, pp. 46--49. This simply removes the redundant upper-bound proof. -/
noncomputable def toChain (P : QuotientInsertionPrefix F Q ⊤) : InsertionChain F where
  initial := P.stage ⟨InsertionChainIndex.zero F, InsertionChainIndex.zero_le F ⊤⟩
  stage := fun α ↦ P.stage ⟨α, show (α : InsertionChainIndex F) ≤ ⊤ from le_top⟩
  stage_zero := rfl
  stage_ccc := fun α ↦ P.stage_ccc ⟨α, show (α : InsertionChainIndex F) ≤ ⊤ from le_top⟩
  stage_dense := fun α ↦ P.stage_dense ⟨α, show (α : InsertionChainIndex F) ≤ ⊤ from le_top⟩
  embedding := fun {α β : InsertionChainIndex F} h ↦
    P.embedding (α := ⟨α, show (α : InsertionChainIndex F) ≤ ⊤ from le_top⟩) (β := ⟨β, show (β : InsertionChainIndex F) ≤ ⊤ from le_top⟩) h
  embedding_injective := fun h ↦ (P.embedding_complete h).1
  embedding_id := fun (α : InsertionChainIndex F) ↦
    P.embedding_id ⟨α, show α ≤ (⊤ : InsertionChainIndex F) from le_top⟩
  embedding_comp := fun hab hbc ↦ P.embedding_comp hab hbc
  embedding_dense := fun hab a ha ↦ P.embedding_dense hab a ha
  successor := fun γ ↦ P.successor γ le_top
  limit_union := by
    intro δ hδ a ha
    obtain ⟨α, hα, x, hx, heq⟩ := P.limit_union ⟨δ, show δ ≤ (⊤ : InsertionChainIndex F) from le_top⟩ hδ a ha
    exact ⟨α.val, hα, x, hx, heq⟩

/-- The final chain sees exactly the prefix history, even for arbitrary history-dependent rules.
Source: the final extraction in Theorem 8.2, p. 62. Proof: data fields are definitionally
identical; the proof of the cardinal bound does not affect a history. -/
theorem toChain_history (P : QuotientInsertionPrefix F Q ⊤) (γ : F.Index) :
    P.toChain.quotientHistory (fun α ↦ P.quotient ⟨α, show (α : InsertionChainIndex F) ≤ ⊤ from le_top⟩)
      (fun β ↦ P.size ⟨β, show (β : InsertionChainIndex F) ≤ ⊤ from le_top⟩) γ = P.history γ le_top := rfl

end QuotientInsertionPrefix
end Paper
