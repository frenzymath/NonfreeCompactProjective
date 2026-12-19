import Paper.Tree.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Finite and distinct restrictions of a branch

Source: Definition 3.3, page 11, and the proof of Corollary 3.17, page 17, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Restrictions of a branch have finite length, and their level and choice are unique.

Source: Definition 3.3, page 11, and Corollary 3.17, page 17, of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: A node of length omega is neither the root nor a terminal node, since both
have finite length. Write it as a branch of triples `f`. Its restriction at `(i,m)`
is a terminal node with exactly `i` preceding triples and last scalar `f i m`, so
its length is `i+1`, strictly below omega. Equality of two restrictions gives
equality of their lists of preceding triples and hence equality of the levels.
At the common level, equality of the last scalars gives equality of the choices
because each triple is an order embedding, and therefore injective.
-/
theorem Tree.branch_restriction_properties {L : Set (Ordinal.{u})} (I : Tree L)
    (η : I.Node) (hη : η.length = Ordinal.omega0) :
    (∀ (i : ℕ) (m : Fin 3), (η.restrict i m).length < Ordinal.omega0) ∧
      Function.Injective (fun p : ℕ × Fin 3 ↦ η.restrict p.1 p.2) := by
  rcases η with ⟨η, hmem⟩
  cases η with
  | root =>
      exact False.elim (ne_of_lt Ordinal.omega0_pos hη)
  | terminal ts a =>
      exact False.elim ((Ordinal.natCast_lt_omega0 (ts.length + 1)).ne hη)
  | branch f =>
      constructor
      · intro i m
        simpa only [Tree.Node.length, Tree.Node.restrict, RawNode.restrict,
          RawNode.length, List.length_ofFn] using Ordinal.natCast_lt_omega0 (i + 1)
      · rintro ⟨i, m⟩ ⟨j, n⟩ h
        have heq := congrArg Subtype.val h
        change RawNode.terminal (List.ofFn (fun k : Fin i ↦ f k)) (f i m) =
          RawNode.terminal (List.ofFn (fun k : Fin j ↦ f k)) (f j n) at heq
        have hij : i = j := by
          simpa only [List.length_ofFn] using
            congrArg List.length (RawNode.terminal.inj heq).1
        subst j
        have hmn : m = n := (f i).injective (RawNode.terminal.inj heq).2
        subst n
        rfl

end Paper
