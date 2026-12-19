import Mathlib.ModelTheory.Complexity

/-!
# Restricting the free names of quantifier-free formulas

Source: the finite atomic-test argument of Proposition 3.7, printed p. 14 of
`literature/nonfree_tree_algebra_lecture.pdf`. Restricting the name set changes
neither atomic nor Boolean formula constructors, so introduces no quantifiers.
-/

namespace FirstOrder.Language.BoundedFormula

universe u v w x

/-- Restricting the free names of a quantifier-free formula preserves its
quantifier-free property. Source: Proposition 3.7, p. 14, finite-name expansion.
Proof: induction on the quantifier-free derivation; falsum stays falsum,
equalities and relations stay atomic, and implication preserves the result. -/
theorem IsQF.restrictFreeVar {L : Language.{u, v}} {α : Type w} {β : Type x}
    [DecidableEq α] {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF)
    (f : φ.freeVarFinset → β) : (φ.restrictFreeVar f).IsQF := by
  induction h generalizing β with
  | falsum => exact .falsum
  | of_isAtomic h =>
      cases h with
      | equal => exact (IsAtomic.equal _ _).isQF
      | rel => exact (IsAtomic.rel _ _).isQF
  | imp h₁ h₂ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

end FirstOrder.Language.BoundedFormula
