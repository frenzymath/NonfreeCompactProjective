import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Concept

/-!
# Double-annihilator closure laws

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Proposition 6.5,
pp. 36–37, in `literature/nonfree_tree_algebra_lecture.pdf`.

The paper's set-valued annihilator is Mathlib's `upperPolar` for the relation
`fun x a ↦ a ⊓ x = ⊥`, as in Definition 6.4.  This module records the closure
properties used in the regular-ideal construction.
-/

namespace Paper

/--
For subsets of a Boolean algebra, the annihilator is antitone, extensive after
two applications, and has the stated triple and quadruple identities.

Source: Proposition 6.5, pp. 36–37 of
`literature/nonfree_tree_algebra_lecture.pdf`, the paragraph beginning
"If I ⊆ J, then J⊥ ⊆ I⊥".

Proof: If `S ⊆ T` and an element is disjoint from every member of `T`, it is
disjoint from every member of `S`, giving `T⊥ ⊆ S⊥`.  If `a ∈ S` and `b ∈ S⊥`,
then `b ⊓ a = ⊥` by the definition of the annihilator; commutativity gives
`a ⊓ b = ⊥`, so `a ∈ S⊥⊥`.  Applying this extensivity statement to `S⊥`
gives `S⊥ ⊆ S⊥⊥⊥`, while antitonicity applied to `S ⊆ S⊥⊥` gives the reverse
inclusion, hence `S⊥⊥⊥ = S⊥`.  Applying annihilation once more to this equality
gives `S⊥⊥⊥⊥ = S⊥⊥`, so the double annihilator is fixed.  The argument is
purely set-theoretic apart from commutativity of the Boolean-algebra meet and
also covers the empty subset and the trivial Boolean algebra.
-/
theorem annihilator_closure {A : Type*} [BooleanAlgebra A] (S T : Set A) :
    (S ⊆ T →
        upperPolar (fun x a : A ↦ a ⊓ x = ⊥) T ⊆
          upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S) ∧
      S ⊆ upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
        (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S) ∧
      upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
          (upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
            (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S)) =
        upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S ∧
      upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
          (upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
            (upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
              (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S))) =
        upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
          (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S) := by
  have hanti : ∀ {U V : Set A}, U ⊆ V →
      upperPolar (fun x a : A ↦ a ⊓ x = ⊥) V ⊆
        upperPolar (fun x a : A ↦ a ⊓ x = ⊥) U := by
    intro U V h a ha b hb
    exact ha (h hb)
  have hext : ∀ U : Set A, U ⊆ upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
      (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) U) := by
    intro U a ha b hb
    simpa [inf_comm] using hb ha
  have htriple :
      upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
          (upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
            (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S)) =
        upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S := by
    apply Set.Subset.antisymm
    · exact hanti (hext S)
    · exact hext (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) S)
  exact ⟨hanti, hext S, htriple, congrArg
    (upperPolar (fun x a : A ↦ a ⊓ x = ⊥)) htriple⟩

end Paper

