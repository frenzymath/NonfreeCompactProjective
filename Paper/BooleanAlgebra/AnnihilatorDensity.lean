import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Ideal
import Mathlib.Order.Concept

/-!
# The double-annihilator membership test

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Proposition 6.5,
p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`.

Annihilation is the set polar for the relation `fun x b ↦ b ⊓ x = ⊥`, as in Definition 6.4.
The theorem records both the positive-element density test and its consequence for an ideal
fixed by double annihilation. The two conclusions are its first and second conjuncts.
-/

namespace Paper

/-- The double-annihilator membership test and its nonmembership witness for a fixed ideal.

Source: Proposition 6.5, p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`, the paragraph
beginning "We verify that this lattice is Boolean" and the later uniqueness paragraph.

Proof: Suppose `⊥ < d ≤ a` and no positive member of `I` lies below `d`. For every `t ∈ I`,
downward closure puts `d ⊓ t` in `I`, since `d ⊓ t ≤ t`. It also lies below `d`, so it must
be bottom: otherwise it would be a positive member of `I` below `d`. Thus `d` annihilates
`I`. As `a ⊓ d = d ≠ ⊥`, this rules out membership of `a` in the double annihilator.
Taking the contrapositive proves the forward implication of the density test.

Conversely suppose the density test holds and `b` annihilates `I`. If `a ⊓ b ≠ ⊥`, then
`d = a ⊓ b` is positive and below `a`, so choose a positive `x ∈ I` with `x ≤ d`. We have
`x ≤ b`, hence `b ⊓ x = x`; annihilation also gives `b ⊓ x = ⊥`, a contradiction.
Therefore `a ⊓ b = ⊥` for every annihilator element `b`, proving double-annihilator
membership and the reverse implication.

Finally, if `I` is fixed by double annihilation and `a ∉ I`, then `a` is not in its double
annihilator. Negating the established test yields `⊥ < d ≤ a` with no positive member of
`I` below `d`. The first argument shows that `d` annihilates every element of `I`, giving
the witness in the second conjunct. All uses of negation here are classical. The argument
also applies to the trivial Boolean algebra and to the bottom and top ideals.
-/
theorem annihilator_density_test {A : Type*} [BooleanAlgebra A]
    (I : Order.Ideal A) (a : A) :
    (a ∈ upperPolar (fun x b : A ↦ b ⊓ x = ⊥)
        (upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (I : Set A)) ↔
      ∀ d : A, ⊥ < d → d ≤ a → ∃ x ∈ I, ⊥ < x ∧ x ≤ d) ∧
    ((I : Set A) = upperPolar (fun x b : A ↦ b ⊓ x = ⊥)
        (upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (I : Set A)) →
      a ∉ I → ∃ d : A, ⊥ < d ∧ d ≤ a ∧ ∀ x ∈ I, d ⊓ x = ⊥) := by
  classical
  have htest :
      a ∈ upperPolar (fun x b : A ↦ b ⊓ x = ⊥)
          (upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (I : Set A)) ↔
        ∀ d : A, ⊥ < d → d ≤ a → ∃ x ∈ I, ⊥ < x ∧ x ≤ d := by
    constructor
    · intro ha d hd hda
      by_contra hnone
      have hdI : d ∈ upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (I : Set A) := by
        intro x hx
        by_contra hdx
        exact hnone ⟨d ⊓ x, I.lower inf_le_right hx,
          bot_lt_iff_ne_bot.mpr hdx, inf_le_left⟩
      exact hd.ne' (by simpa only [inf_of_le_right hda] using ha hdI)
    · intro h b hb
      by_contra hab
      obtain ⟨x, hx, hx0, hxd⟩ :=
        h (a ⊓ b) (bot_lt_iff_ne_bot.mpr hab) inf_le_left
      exact hx0.ne' (by
        simpa only [inf_of_le_right (hxd.trans inf_le_right)] using hb hx)
  refine ⟨htest, ?_⟩
  intro hfix ha
  have hnot : ¬ ∀ d : A, ⊥ < d → d ≤ a → ∃ x ∈ I, ⊥ < x ∧ x ≤ d := by
    intro h
    apply ha
    change a ∈ (I : Set A)
    rw [hfix]
    exact htest.mpr h
  simp only [not_forall] at hnot
  obtain ⟨d, hd, hda, hnone⟩ := hnot
  refine ⟨d, hd, hda, ?_⟩
  intro x hx
  by_contra hdx
  exact hnone ⟨d ⊓ x, I.lower inf_le_right hx,
    bot_lt_iff_ne_bot.mpr hdx, inf_le_left⟩

end Paper
