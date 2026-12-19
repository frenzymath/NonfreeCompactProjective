import Mathlib.ModelTheory.Semantics
import Paper.Tree.Language
import Paper.Tree.RestrictionComposition

/-!
# Semantic normal forms of tree-language terms

Source: the composition rule after Definition 3.6, page 13, and the term analysis
in Lemma 4.14, pages 29–30, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u v

/-- A tree-language term uniformly evaluates to the root, one of its names, or one
restriction of one name. The same alternative works for every assignment.
Source: Definition 3.6, page 13, and Lemma 4.14, page 29.

Proof: Induct on the term. A variable is its own name and the root is constant.
A unary restriction fixes a root-valued term, restricts a name-valued term once,
and composes with a restriction-valued term by the smaller-index composition rule.
The comparison of the two indices is independent of the assignment. -/
theorem term_realize_normal_form {L : Set (Ordinal.{u})} (I : Paper.Tree L)
    {α : Type v} (t : language.Term α) :
    (∀ a : α → I.Node, t.realize a = I.root) ∨
      (∃ x : α, ∀ a : α → I.Node, t.realize a = a x) ∨
      ∃ (x : α) (i : ℕ) (m : Fin 3),
        ∀ a : α → I.Node, t.realize a = (a x).restrict i m := by
  induction t with
  | var x => exact Or.inr (Or.inl ⟨x, fun _ ↦ rfl⟩)
  | @func n f ts ih =>
      cases f with
      | root => exact Or.inl (fun _ ↦ rfl)
      | restrict i m =>
          rcases ih 0 with hr | ⟨x, hx⟩ | ⟨x, j, s, hx⟩
          · exact Or.inl (fun a ↦ by
              change ((ts 0).realize a).restrict i m = I.root
              rw [hr a, (I.restriction_composition).2.2 i m])
          · exact Or.inr (Or.inr ⟨x, i, m, fun a ↦ by
              change ((ts 0).realize a).restrict i m = (a x).restrict i m
              rw [hx a]⟩)
          · by_cases hij : i < j
            · exact Or.inr (Or.inr ⟨x, i, m, fun a ↦ by
                change ((ts 0).realize a).restrict i m = (a x).restrict i m
                rw [hx a, (I.restriction_composition).1, ite_eq_left hij]⟩)
            · exact Or.inr (Or.inr ⟨x, j, s, fun a ↦ by
                change ((ts 0).realize a).restrict i m = (a x).restrict j s
                rw [hx a, (I.restriction_composition).1, ite_eq_right hij]⟩)

end Paper.Tree
