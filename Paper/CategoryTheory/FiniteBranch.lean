import Mathlib.Topology.Defs.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Paper.CategoryTheory.FreeCondensed
import Paper.CategoryTheory.FreeMapSection
import Paper.Topology.ClopenTestSpace

/-!
# Finite branch representations

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.10, p. 69.
A morphism `φ : Z[X] ⟶ Z[Y]` determines the section `φ([id_X])` over `X`.
A finite branch representation is an actual finite clopen partition of `X`
together with, on each piece, a finite list of continuous branches to `Y` and
integer coefficients whose sum represents the restriction of this section.
The equality is in the sheafified group of sections on the whole piece.
-/

universe u

open CategoryTheory TopologicalSpace
open scoped BigOperators

namespace Paper

/-- A finite branch representation of a morphism between the free condensed
abelian groups at the fixed bound `κ`.

Source: Definition 10.10, p. 69 of
`literature/nonfree_tree_algebra_lecture.pdf`. The finite index types are `Fin`
types, so repetitions of branch maps and zero coefficients are retained as
separate terms. The clopen pieces are pairwise disjoint and cover `X`; empty
pieces and empty branch lists are permitted, following the convention before
Lemma 10.8. Each piece is the literal induced clopen subspace, packaged by
`clopenTestSpace`, and `represents` says that its integral sum equals the
restriction of `φ([id_X])` along the subtype inclusion. This defines the data
and its correctness condition without claiming that every morphism has such a
representation; that existence assertion is Lemma 10.11(ii).
-/
structure FiniteBranchRepresentation {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) {X Y : TestSpaceCategory κ}
    (φ : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ Y) where
  /-- Number of pieces in the clopen partition. -/
  pieceCount : ℕ
  /-- The clopen subsets forming the partition. -/
  piece : Fin pieceCount → Clopens X.obj
  /-- Distinct pieces are disjoint; empty pieces may be retained. -/
  disjoint : Pairwise (fun i j =>
    Disjoint (piece i : Set X.obj) (piece j : Set X.obj))
  /-- The pieces cover the entire domain. -/
  covers : (⋃ i, (piece i : Set X.obj)) = Set.univ
  /-- Number of branch occurrences on each piece. -/
  branchCount : Fin pieceCount → ℕ
  /-- Integral coefficients, with no nonzero requirement. -/
  coeff : ∀ i, Fin (branchCount i) → ℤ
  /-- Continuous branches from a partition piece to the target test space. -/
  branch : ∀ i, Fin (branchCount i) → (clopenTestSpace X (piece i) ⟶ Y)
  /-- The branch sum equals the restriction of the section corresponding to `φ`. -/
  represents : ∀ i,
    (freeCondensedAbelian hκ Y).obj.map (clopenTestSpaceι X (piece i)).op
      (freeCondensedMapSection hκ X Y φ) =
        ∑ a, coeff i a •
          freeCondensedBracket hκ Y (clopenTestSpace X (piece i)) (branch i a)

end Paper
