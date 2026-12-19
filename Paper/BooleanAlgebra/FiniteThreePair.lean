import Paper.BooleanAlgebra.FiniteTerms

/-!
# The three-pair obstruction

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 3.1, p. 10.

The paper compares Boolean equations in two variables by evaluating the finite
Boolean-equation syntax of Definition 2.8 on the three ordered pairs.
-/

namespace Paper

/-- Three ordered pairs have the same Boolean equations in two variables when every
Boolean equation in the two variable slots holds on one pair exactly when it holds
on each of the other two pairs.

Source: Lemma 3.1 of `literature/nonfree_tree_algebra_lecture.pdf`, p. 10.
The equation syntax and evaluation are those of Definition 2.8, represented by
`FiniteBooleanEquation 2` and `BooleanEquation.Satisfies`.
-/
def SameFiniteBooleanEquations {B : Type*} [BooleanAlgebra B]
    (a y₀ y₁ y₂ : B) : Prop :=
  ∀ e : FiniteBooleanEquation 2,
    (e.Satisfies (fun i ↦ if i = 0 then a else y₀) ↔
      e.Satisfies (fun i ↦ if i = 0 then a else y₁)) ∧
      (e.Satisfies (fun i ↦ if i = 0 then a else y₀) ↔
        e.Satisfies (fun i ↦ if i = 0 then a else y₂))

/-- Lemma 3.1 (the three-pair obstruction): equal Boolean equations on the three
ordered pairs prevent `a ≤ y₀` and `a ∧ y₁ ∧ y₂ = ⊥` when `a` is positive.

Proof source: Lemma 3.1 of `literature/nonfree_tree_algebra_lecture.pdf`, p. 10.
For every `y`, Boolean decomposition gives
`a = (a ∧ y) ∨ (a ∧ ¬y)`, so `a ∧ ¬y = ⊥` is equivalent to `a ≤ y`.
The hypothesis `a ≤ y₀` therefore makes the equation `z₀ ∧ ¬z₁ = 0`
hold on `(a,y₀)`. Equality of the Boolean-equation types transfers it to
`(a,y₁)` and `(a,y₂)`, yielding `a ≤ y₁` and `a ≤ y₂`. Hence
`a ∧ y₁ ∧ y₂ = a > 0`, contradicting the second assumed condition.
-/
theorem finiteThreePairObstruction {B : Type*} [BooleanAlgebra B]
    {a y₀ y₁ y₂ : B} (ha : ⊥ < a)
    (h_equations : SameFiniteBooleanEquations a y₀ y₁ y₂) :
    ¬ (a ≤ y₀ ∧ a ⊓ y₁ ⊓ y₂ = ⊥) := by
  intro hbad
  rcases hbad with ⟨ha0, hzero⟩
  let e : FiniteBooleanEquation 2 :=
    ⟨.inf (.symbol 0) (.compl (.symbol 1)), .bot⟩
  have he0 : e.Satisfies (fun i ↦ if i = 0 then a else y₀) := by
    change a ⊓ y₀ᶜ = ⊥
    apply le_antisymm
    · calc
        a ⊓ y₀ᶜ ≤ a ⊓ aᶜ := inf_le_inf_left a (compl_anti ha0)
        _ = ⊥ := inf_compl_eq_bot
    · exact bot_le
  have he1 : e.Satisfies (fun i ↦ if i = 0 then a else y₁) := by
    apply (h_equations e).1.mp he0
  have he2 : e.Satisfies (fun i ↦ if i = 0 then a else y₂) := by
    apply (h_equations e).2.mp he0
  have hcomp1 : a ⊓ y₁ᶜ = (⊥ : B) := by
    exact he1
  have hcomp2 : a ⊓ y₂ᶜ = (⊥ : B) := by
    exact he2
  have ha1 : a ≤ y₁ := by
    apply inf_eq_left.mp
    calc
      a ⊓ y₁ = a ⊓ y₁ ⊔ ⊥ := (sup_bot_eq _).symm
      _ = a ⊓ y₁ ⊔ a ⊓ y₁ᶜ := by rw [hcomp1]
      _ = a := sup_inf_inf_compl
  have ha2 : a ≤ y₂ := by
    apply inf_eq_left.mp
    calc
      a ⊓ y₂ = a ⊓ y₂ ⊔ ⊥ := (sup_bot_eq _).symm
      _ = a ⊓ y₂ ⊔ a ⊓ y₂ᶜ := by rw [hcomp2]
      _ = a := sup_inf_inf_compl
  have hmeet : a ⊓ y₁ ⊓ y₂ = a := by
    rw [inf_eq_left.mpr ha1, inf_eq_left.mpr ha2]
  exact ha.ne_bot (hmeet.symm.trans hzero)

end Paper
