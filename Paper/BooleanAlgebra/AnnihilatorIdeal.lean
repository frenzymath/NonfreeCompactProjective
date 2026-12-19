import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Ideal
import Mathlib.Order.Concept

/-!
# Annihilators are order ideals

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 6.4, p. 36,
the annihilator paragraph and the sentence "This is an ideal".

The annihilator is Mathlib's `upperPolar` for the relation `fun x a ↦ a ⊓ x = ⊥`.
The theorem uses `Order.IsIdeal`; its `toIdeal` method packages the same underlying set
as an `Order.Ideal`, without choosing any new data.
-/

namespace Paper.BooleanAlgebra

/-- The annihilator of any subset of a Boolean algebra is an order ideal.

Source: Definition 6.4, p. 36 of `literature/nonfree_tree_algebra_lecture.pdf`,
the sentence "This is an ideal" and its following meet calculation. The calculation
works for an arbitrary subset `S`, without requiring that `S` itself be an ideal.

Proof: The bottom element annihilates every `x ∈ S`, since `⊥ ⊓ x = ⊥`, so the
annihilator is nonempty. If `a` annihilates `S` and `b ≤ a`, then for every `x ∈ S`,
`b ⊓ x ≤ a ⊓ x = ⊥`; bottom minimality gives `b ⊓ x = ⊥`. Thus the annihilator is
downward closed. If `a` and `b` annihilate `S`, distributivity gives
`(a ⊔ b) ⊓ x = (a ⊓ x) ⊔ (b ⊓ x) = ⊥` for every `x ∈ S`. Hence `a ⊔ b` is an
annihilator element above both `a` and `b`, proving directedness. These are precisely
the three fields of `Order.IsIdeal`. Equivalently, bottom membership and binary-join
closure give closure under all finite joins, including the empty join.

No properness or nontriviality hypothesis is needed: an empty `S` has the whole algebra
as annihilator, and in a trivial Boolean algebra the same argument gives its unique ideal.
-/
theorem annihilator_isIdeal {A : Type*} [BooleanAlgebra A] (S : Set A) :
    Order.IsIdeal (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S) := by
  refine ⟨?_, ⟨⊥, fun x _ ↦ bot_inf_eq x⟩, ?_⟩
  · intro a b hab hb x hx
    exact le_bot_iff.mp ((inf_le_inf_right x hab).trans_eq (hb hx))
  · intro a ha b hb
    refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
    intro x hx
    exact (inf_sup_right a b x).trans (by rw [ha hx, hb hx, sup_idem])

end Paper.BooleanAlgebra
