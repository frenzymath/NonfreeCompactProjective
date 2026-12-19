import Paper.BooleanAlgebra.InsertionChain
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Index calculations for insertion chains

Source: Definition 7.6, pp. 46--49, and Lemma 8.6, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

open scoped Cardinal

universe u

namespace Paper

/-- The explicit ordinal-zero stage is the least stage.
Source: Definition 7.6, pp. 46--49 of `literature/nonfree_tree_algebra_lecture.pdf`.
The order is the ordinal order with a final element adjoined. -/
theorem InsertionChainIndex.zero_le (F : TestFamily.{u}) :
    ∀ α : InsertionChainIndex F, (InsertionChainIndex.zero F : InsertionChainIndex F) ≤ α := by
  intro α
  cases α with
  | none => exact le_top
  | some a =>
    apply WithTop.coe_le_coe.mpr
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    simp only [InsertionChainIndex.zero, OrderIso.symm_apply_apply]
    change (0 : Ordinal) ≤ (a.toOrd).val
    exact bot_le

/-- Induction on the stage indices, separating zero, successors and nonzero limits.
Source: the insertion recursion in Definition 7.6, pp. 46--49 of
`literature/nonfree_tree_algebra_lecture.pdf`. This is Mathlib's well-founded
successor-order induction, with the minimal index identified with ordinal zero. -/
theorem InsertionChainIndex.induction (F : TestFamily.{u}) (P : InsertionChainIndex F → Prop)
    (h0 : P (InsertionChainIndex.zero F))
    (hs : ∀ γ : F.Index, P γ → P (InsertionChainIndex.succ F γ))
    (hl : ∀ δ, Order.IsSuccLimit δ → (∀ α < δ, P α) → P δ) : ∀ α, P α := by
  intro α
  induction α using SuccOrder.limitRecOn with
  | isMin α hα =>
    have heq : α = ↑(InsertionChainIndex.zero F) :=
      le_antisymm (hα (InsertionChainIndex.zero_le F α)) (InsertionChainIndex.zero_le F α)
    simpa only [heq] using h0
  | succ α hα ih =>
    rcases WithTop.ne_top_iff_exists.mp
      (show α ≠ ⊤ from fun h ↦ hα (h ▸ isMax_top)) with ⟨γ, rfl⟩
    exact hs γ ih
  | isSuccLimit δ hδ ih => exact hl δ hδ ih

/-- Countably many proper stages have a common proper upper bound.
Source: regularity argument in Lemma 8.6, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`. Take the ordinal supremum;
regularity and uncountability keep it below the initial ordinal. -/
theorem InsertionChainIndex.exists_upper_bound (F : TestFamily.{u}) (f : ℕ → F.Index) :
    ∃ β : F.Index, ∀ n, f n ≤ β := by
  let g : ULift.{u} ℕ → Ordinal.{u} := fun n ↦ (f n.down).toOrd
  have hg : (⨆ n, g n) < F.lam.ord := by
    apply Ordinal.iSup_lt_of_lt_cof
    · simpa only [Cardinal.mk_uLift, Cardinal.lift_aleph0, Cardinal.mk_nat,
        F.regular.cof_ord] using F.uncountable
    · intro n
      exact ((f n.down).toOrd).property
  refine ⟨Ordinal.ToType.mk ⟨⨆ n, g n, hg⟩, ?_⟩
  intro n
  apply Ordinal.ToType.mk.symm.le_iff_le.mp
  simpa only [OrderIso.symm_apply_apply] using
    (show (f n).toOrd ≤ ⟨⨆ i, g i, hg⟩ from Ordinal.le_iSup g (ULift.up n))

/-- There are at most `λ` stages, including the final stage.
Source: Definition 7.6 and the limit count in Lemma 8.6, pp. 46--49 and 60 of
`literature/nonfree_tree_algebra_lecture.pdf`. The index has cardinality
`λ + 1 = λ` because `λ` is infinite. -/
theorem InsertionChainIndex.cardinal_mk_le (F : TestFamily.{u}) :
    Cardinal.mk (InsertionChainIndex F) ≤ F.lam := by
  change Cardinal.mk (WithTop F.Index) ≤ F.lam
  rw [WithTop, Cardinal.mk_option]
  simp only [TestFamily.Index, Cardinal.mk_ord_toType]
  exact Cardinal.add_le_of_le F.uncountable.le le_rfl
    (Cardinal.one_le_aleph0.trans F.uncountable.le)

end Paper
