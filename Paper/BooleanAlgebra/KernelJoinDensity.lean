import Paper.BooleanAlgebra.Kernel
import Paper.BooleanAlgebra.OrderDensity
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# A kernel containing a family with supremum one is dense

Source: the dense-kernel paragraph of the proof of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- If a Boolean homomorphism kills a family whose supremum is one, its kernel is dense.

Source: proof of Theorem 8.2, p. 62 of
`literature/nonfree_tree_algebra_lecture.pdf`, using Lemma 6.2.

Proof: For positive `x`, distribute its meet over the supremum of the family. If every
meet were zero then `x` would be zero. A nonzero meet is positive, lies below `x`, and
maps to zero by preservation of binary meets. The index type may be empty: the hypothesis
then forces the domain to be trivial, so there is no positive `x` to consider.
-/
theorem isOrderDense_kernel_of_iSup_eq_top {B Q ι : Type*}
    [CompleteBooleanAlgebra B] [BooleanAlgebra Q] (q : BoundedLatticeHom B Q)
    (a : ι → B) (ha : (⨆ i, a i) = ⊤) (hzero : ∀ i, q (a i) = ⊥) :
    IsOrderDense (booleanKernel q) := by
  intro x hx
  have hsome : ∃ i, x ⊓ a i ≠ ⊥ := by
    by_contra hn
    have hz : ∀ i, x ⊓ a i = ⊥ := by simpa using hn
    apply hx.ne'
    calc
      x = x ⊓ ⨆ i, a i := by rw [ha, inf_top_eq]
      _ = ⨆ i, x ⊓ a i := inf_iSup_eq x a
      _ = ⊥ := by simp only [hz, iSup_bot]
  obtain ⟨i, hi⟩ := hsome
  refine ⟨x ⊓ a i, ?_, bot_lt_iff_ne_bot.mpr hi, inf_le_left⟩
  change q (x ⊓ a i) = ⊥
  rw [map_inf, hzero, inf_bot_eq]

end Paper
