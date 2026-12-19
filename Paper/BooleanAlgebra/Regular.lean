import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Data.Set.Pairwise.Basic
import Paper.BooleanAlgebra.Hom

/-!
# Antichains and regular Boolean embeddings

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 2.18,
p. 9 of `literature/nonfree_tree_algebra_lecture.pdf`.

The paper calls two positive Boolean elements compatible when their meet is positive,
and calls a set of pairwise disjoint positive elements an antichain. Maximality is
expressed by compatibility with every positive element. A regular embedding is one
that sends every maximal antichain to a maximal antichain.
-/

namespace Paper.BooleanAlgebra

/-- Two elements of a Boolean algebra are compatible when their meet is positive.

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 2.18,
p. 9 of `literature/nonfree_tree_algebra_lecture.pdf`. In a Boolean algebra,
`a ⊓ b ≠ ⊥` already implies that both elements are positive.
-/
def IsCompatible {B : Type*} [BooleanAlgebra B] (a b : B) : Prop :=
  a ⊓ b ≠ ⊥

/-- A Boolean antichain is a set of pairwise disjoint positive elements.

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 2.18,
p. 9 of `literature/nonfree_tree_algebra_lecture.pdf`. Pairwise disjointness is
Boolean disjointness (`a ⊓ b = ⊥`), rather than incomparability in the lattice order.
-/
def IsAntichain {B : Type*} [BooleanAlgebra B] (M : Set B) : Prop :=
  (∀ a ∈ M, a ≠ ⊥) ∧ M.PairwiseDisjoint id

/-- A maximal Boolean antichain is an antichain compatible with every positive element.

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 2.18,
p. 9 of `literature/nonfree_tree_algebra_lecture.pdf`. This is equivalent to saying
that no further positive element can be added while preserving pairwise disjointness.
-/
def IsMaximalAntichain {B : Type*} [BooleanAlgebra B] (M : Set B) : Prop :=
  IsAntichain M ∧ ∀ b : B, b ≠ ⊥ → ∃ a ∈ M, IsCompatible b a

/-- A Boolean embedding is regular when it sends every maximal antichain to a maximal
antichain.

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 2.18,
p. 9 of `literature/nonfree_tree_algebra_lecture.pdf`. The first conjunct records
that `f` is an embedding in the sense of `Paper.IsBooleanEmbedding`; the second says
that the image set `f '' M` is maximal whenever `M` is.
-/
def IsRegularEmbedding {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) : Prop :=
  Paper.IsBooleanEmbedding f ∧
    ∀ M : Set A, IsMaximalAntichain M → IsMaximalAntichain (f '' M)

end Paper.BooleanAlgebra
