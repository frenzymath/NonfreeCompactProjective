import Paper.BooleanAlgebra.Hom
import Paper.BooleanAlgebra.FiniteTerms
import Paper.Codes.Similarity

/-!
# Ordinary representations by codes

Source: Definition 3.22 of `literature/nonfree_tree_algebra_lecture.pdf`, page 19.

An assignment gives each Boolean algebra element one finite or countable code over a
fixed tree. Ordinariness transfers every finite Boolean equation between similar code
tuples. The terms are the existing presentation syntax specialized to `Fin n`, as in
Definition 2.8; this uses the same syntax as tree-algebra presentations.
-/

namespace Paper.CodeRepresentation

universe u v w

/-- An assignment of one code over the tree `I` to each element of `C`.

Source: Definition 3.22, page 19 of `literature/nonfree_tree_algebra_lecture.pdf`.
An assignment alone asserts neither ordinariness nor finiteness.
-/
abbrev Assignment {L : Set (Ordinal.{u})} (I : Tree L)
    (A : CodeAlphabet.{v}) (C : Type w) :=
  C → Code A I.Node

/-- Similar code tuples transfer all Boolean equations on their named elements.

Source: Definition 3.22, page 19 of `literature/nonfree_tree_algebra_lecture.pdf`.
The finite syntax is `FiniteBooleanTerm n = BooleanTerm (Fin n)` from Definition 2.8.
Constants, empty tuples, and repeated entries are included. Codes themselves may be
finite or countable; the Boolean equations always have finitely many variable slots.
-/
def IsOrdinary {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {C : Type w} [BooleanAlgebra C]
    (c : Assignment I A C) : Prop :=
  ∀ {n : ℕ} (x y : Fin n → C),
    CodeTupleSimilarFin (fun i ↦ c (x i)) (fun i ↦ c (y i)) →
      ∀ (t t' : FiniteBooleanTerm n),
        t.eval x = t'.eval x ↔ t.eval y = t'.eval y

/-- Every member of the Boolean subalgebra `S` receives a finite code.

Source: Definition 3.22, page 19 of `literature/nonfree_tree_algebra_lecture.pdf`.
Codes of elements outside `S` are unrestricted and may be countable.
-/
def IsFiniteOnSubalgebra {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {C : Type w} [BooleanAlgebra C]
    (c : Assignment I A C) (S : BooleanSubalgebra C) : Prop :=
  ∀ x : C, x ∈ S → (c x).IsFinite

end Paper.CodeRepresentation
