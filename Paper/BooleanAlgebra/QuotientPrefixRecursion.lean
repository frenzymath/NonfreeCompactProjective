import Paper.Order.CoherentRecursion
import Paper.BooleanAlgebra.QuotientPrefixZero
import Paper.BooleanAlgebra.QuotientPrefixSuccessor
import Paper.BooleanAlgebra.QuotientPrefixLimit

/-!
# Coherent recursion of quotient insertion prefixes

Source: Definition 7.6 and the construction in Theorem 8.2, printed pp. 46--49 and 61--62
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- Assemble the closed prefixes using their proved restriction identities and the zero,
successor and limit extension statements.

Source: Definition 7.6 and Theorem 8.2, pp. 46--49 and 61--62.
Proof: apply coherent well-founded choice to prefixes that follow the fixed local rule,
using restriction equality as compatibility. At zero use the seed prefix. At a successor
extend the predecessor prefix, and use nested restriction and compatibility to retain
all smaller prefixes. At a nonzero limit use the compatible-prefix limit construction.
Extract the prefix at the final index. -/
theorem exists_fullQuotientInsertionPrefix (F : TestFamily.{u})
    {Q : Type v} [CompleteBooleanAlgebra Q] [Nontrivial Q]
    (S : InsertionStage.{u}) (hSdense : IsOrderDense (S.dense : Set S.Carrier))
    (hSccc : BooleanAlgebra.IsCCC S.Carrier) (hsize0 : Cardinal.mk S.dense ≤ F.lam)
    (q0 : BoundedLatticeHom S.Carrier Q)
    (iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q)
    (point : ∀ γ : F.Index, (H : QuotientInsertionHistory F Q γ) →
      (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier)
    (hpoint : ∀ (γ : F.Index) (H : QuotientInsertionHistory F Q γ),
      H.quotient (point γ H) = ⊥) :
    ∃ P : QuotientInsertionPrefix F Q ⊤, P.Follows S q0 iota point := by
  classical
  let A (δ : InsertionChainIndex F) :=
    {P : QuotientInsertionPrefix F Q δ // P.Follows S q0 iota point}
  let R (α β : InsertionChainIndex F) (h : α < β) (a : A α) (b : A β) :=
    b.val.restrict h.le = a.val
  have extend : ∀ δ (f : ∀ α, α < δ → A α),
      (∀ α β (hα : α < δ) (hβ : β < δ) (hαβ : α < β),
        R α β hαβ (f α hα) (f β hβ)) →
      ∃ a : A δ, ∀ α (hα : α < δ), R α δ hα (f α hα) a := by
    intro δ
    induction δ using SuccOrder.limitRecOn with
    | isMin δ hmin =>
      intro f hf
      have heq : δ = (InsertionChainIndex.zero F : InsertionChainIndex F) :=
        le_antisymm (hmin (InsertionChainIndex.zero_le F δ))
          (InsertionChainIndex.zero_le F δ)
      subst δ
      obtain ⟨P, hP⟩ := exists_zeroQuotientInsertionPrefix F S hSdense hSccc hsize0
        q0 iota point
      exact ⟨⟨P, hP⟩, fun α hα ↦ (not_lt_of_ge (InsertionChainIndex.zero_le F α) hα).elim⟩
    | succ δ hnot ih =>
      intro f hf
      cases δ using WithTop.recTopCoe with
      | top => exact (hnot isMax_top).elim
      | coe γ =>
        have hγ : (γ : InsertionChainIndex F) < Order.succ (γ : InsertionChainIndex F) :=
          Order.lt_succ_of_not_isMax hnot
        obtain ⟨P, hP, hres⟩ := exists_successorQuotientInsertionPrefix F S q0 iota point
          hpoint γ (f γ hγ).val (f γ hγ).property
        refine ⟨⟨P, hP⟩, ?_⟩
        intro α hα
        have hαγ : α ≤ (γ : InsertionChainIndex F) :=
          (Order.lt_succ_iff_of_not_isMax hnot).mp hα
        change P.restrict hα.le = (f α hα).val
        calc
          P.restrict hα.le = (P.restrict (Order.le_succ _)).restrict hαγ :=
            (P.restrict_restrict (Order.le_succ _) hαγ).symm
          _ = (f γ hγ).val.restrict hαγ := congrArg (fun p ↦ p.restrict hαγ) hres
          _ = (f α hα).val := by
            rcases lt_or_eq_of_le hαγ with hlt | rfl
            · exact hf α γ hα hγ hlt
            · exact (f γ hγ).val.restrict_self
    | isSuccLimit δ hδ ih =>
      intro f hf
      obtain ⟨P, hP, hres⟩ := exists_limitQuotientInsertionPrefix F S q0 iota point δ hδ
        (fun α hα ↦ (f α hα).val) (fun α hα ↦ (f α hα).property) hf
      exact ⟨⟨P, hP⟩, hres⟩
  obtain ⟨f, hf⟩ := exists_coherent_wellFounded_family R extend
  exact ⟨(f ⊤).val, (f ⊤).property⟩

end Paper
