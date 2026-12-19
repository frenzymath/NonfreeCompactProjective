import Mathlib.Order.BooleanAlgebra.Defs
import Paper.BooleanAlgebra.Hom
import Paper.BooleanAlgebra.Terms
import Paper.Codes.Similarity

/-!
# Ordinary representations by codes

Source: Definition 3.22 of `literature/nonfree_tree_algebra_lecture.pdf`, page 19.

An assignment sends every element of a Boolean algebra to one finite or countable
code over a fixed tree.  It is ordinary when similarity of code tuples transfers
every finite Boolean equation.  The finite Boolean equation syntax and evaluation
are reused from Definition 2.8 (`Paper.BooleanAlgebra.Terms`).
-/

namespace Paper

universe u v w

/-- An assignment of one code over the tree `I` to every element of `C`, as in
Definition 3.22, page 19. -/
abbrev CodeAssignment {L : Set (Ordinal.{u})} (I : Tree L)
    (A : CodeAlphabet.{v}) (C : Type w) :=
  C → Code A I.Node

/-- An assignment of codes is ordinary when similar finite code tuples satisfy
exactly the same Boolean equations in corresponding entries (Definition 3.22,
page 19).  The tuple index is `Fin n`, and `BooleanTerm n` is the finite syntax
of Definition 2.8; constants and the empty tuple are therefore included. -/
def IsOrdinaryRepresentation {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {C : Type w} [BooleanAlgebra C]
    (c : CodeAssignment I A C) : Prop :=
  ∀ {n : Nat} (x y : Fin n → C),
    CodeTupleSimilarFin (fun i => c (x i)) (fun i => c (y i)) →
      ∀ (t t' : BooleanTerm n),
        t.eval x = t'.eval x ↔ t.eval y = t'.eval y

/-- The assignment is finite on the Boolean subalgebra `S` of `C`, meaning that
every element of `S` receives a finite code (Definition 3.22, page 19). -/
def IsFiniteOnSubalgebra {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {C : Type w} [BooleanAlgebra C]
    (c : CodeAssignment I A C) (S : BooleanSubalgebra C) : Prop :=
  ∀ x : C, x ∈ S → (c x).IsFinite

end Paper
