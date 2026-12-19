import Mathlib.Order.WellFounded

/-!
# The three sibling-order cases of Lemma 4

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The three sibling-order cases of Lemma 4.14, p. 29, abstracted to a well-order.
Case zero names the element itself, case one names its least strictly larger cut
member, and case two has no larger cut member and names nothing. -/
def CutOrderRecord {α : Type u} [LinearOrder α] (A : Set α) (x : α)
    (c : Fin 3) (p : Option A) : Prop :=
  (c = 0 ∧ ∃ hx : x ∈ A, p = some ⟨x, hx⟩) ∨
  (c = 1 ∧ x ∉ A ∧ ∃ d : A, p = some d ∧ x < d.val ∧
    ∀ y : A, x < y.val → d.val ≤ y.val) ∨
  (c = 2 ∧ p = none ∧ x ∉ A ∧ ∀ y : A, ¬ x < y.val)

end Paper
