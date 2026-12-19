import Paper.BooleanAlgebra.QuotientInsertionPrefix
import Paper.BooleanAlgebra.DenseCompletionSize

/-!
# The seed of the simultaneous quotient recursion

Source: the initial-stage paragraph of Theorem 8.2, printed pp. 61--62 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- The given seed is a closed quotient prefix through zero, for every factor assignment
and local rule. No successor or nonzero limit is present yet.

Source: Theorem 8.2, pp. 61--62, with the size bound from Lemma 8.6, p. 60.
Proof: use the seed at the unique index, its identity embedding, and the initial quotient.
The dense-completion bound supplies the carrier bound. The strict successor and nonzero
limit clauses have no indices at zero, so require no choices. -/
theorem exists_zeroQuotientInsertionPrefix (F : TestFamily.{u})
    {Q : Type v} [CompleteBooleanAlgebra Q]
    (S : InsertionStage.{u}) (hSdense : IsOrderDense (S.dense : Set S.Carrier))
    (hSccc : BooleanAlgebra.IsCCC S.Carrier) (hsize0 : Cardinal.mk S.dense ≤ F.lam)
    (q0 : BoundedLatticeHom S.Carrier Q)
    (iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q)
    (point : ∀ γ : F.Index, (H : QuotientInsertionHistory F Q γ) →
      (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier) :
    ∃ P : QuotientInsertionPrefix F Q (InsertionChainIndex.zero F),
      P.Follows S q0 iota point := by
  have hsize : Cardinal.mk S.Carrier ≤ F.lam :=
    BooleanAlgebra.cardinal_mk_le_of_dense hSccc S.dense hSdense F.power_aleph0 hsize0
  have hsucc (γ : F.Index) :
      ¬ InsertionChainIndex.succ F γ ≤ (InsertionChainIndex.zero F : InsertionChainIndex F) := by
    intro h
    have hlt : (γ : InsertionChainIndex F) < InsertionChainIndex.succ F γ :=
      Order.lt_succ_of_not_isMax (WithTop.coe_lt_top γ).not_isMax
    exact not_lt_of_ge (InsertionChainIndex.zero_le F γ) (hlt.trans_le h)
  let P : QuotientInsertionPrefix F Q (InsertionChainIndex.zero F) :=
    { stage := fun _ ↦ S
      stage_ccc := fun _ ↦ hSccc
      stage_dense := fun _ ↦ hSdense
      size := fun _ ↦ hsize
      embedding := fun _ ↦ BoundedLatticeHom.id S.Carrier
      embedding_complete := fun _ ↦ ⟨Function.injective_id, by intro U; simp⟩
      embedding_id := fun _ ↦ rfl
      embedding_comp := fun _ _ ↦ rfl
      embedding_dense := fun _ _ ha ↦ ha
      quotient := fun _ ↦ q0
      quotient_comp := fun _ ↦ rfl
      successor := fun γ hγ ↦ (hsucc γ hγ).elim
      limit_union := by
        intro β hβ
        have hmin : IsMin β.val := by
          intro α hα
          rw [le_antisymm β.property (InsertionChainIndex.zero_le F β.val)]
          exact InsertionChainIndex.zero_le F α
        exact (hβ.not_isMin hmin).elim }
  exact ⟨P, rfl, ⟨OrderIso.refl _, fun _ ↦ rfl⟩,
    fun γ hγ ↦ (hsucc γ hγ).elim, fun γ hγ ↦ (hsucc γ hγ).elim⟩

end Paper
