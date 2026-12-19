import Paper.BooleanAlgebra.TermSyntax
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Coordinate semantics of Boolean terms

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.15 and the concrete
construction immediately following it, p. 8.

The paper's two-element algebra is Mathlib's Boolean algebra on `Bool`, with zero
`false` and unit `true`. The points of the coordinate space are exactly the assignments
satisfying the given relations. Each symbol determines the subset where its value is
`true`. Evaluating a finite term in these subsets gives its truth set on those points.
-/

universe u

namespace Paper

/-- The assignments into the two-element Boolean algebra that satisfy all the relations.

Source: the concrete construction after Definition 2.15, p. 8 of
`literature/nonfree_tree_algebra_lecture.pdf`. This type may be empty; no consistency
assumption is imposed on the relation set.
-/
abbrev BooleanSatisfyingAssignment {S : Type u} (R : Set (BooleanEquation S)) : Type u :=
  {a : S → Bool // SatisfiesBooleanRelations R a}

/-- The coordinate subset on which a specified symbol has value one.

Source: the subsets `x_s` in the concrete construction after Definition 2.15, p. 8 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/
def booleanCoordinate {S : Type u} (R : Set (BooleanEquation S)) (s : S) :
    Set (BooleanSatisfyingAssignment R) :=
  {a | a.val s = true}

/-- Evaluation of a finite Boolean term in the coordinate subsets is its truth set
among the satisfying assignments.

Source: the concrete construction after Definition 2.15, p. 8 of
`literature/nonfree_tree_algebra_lecture.pdf`; this is the term-membership fact used
when a separating assignment belongs to exactly one of two term subsets.

Proof: use set extensionality and structural induction on the term. For a symbol,
membership is its defining coordinate condition. For bottom, membership in the empty
set and the equality `false = true` are both false. For top, membership in the universal
set and the equality `true = true` are both true. A meet is interpreted as intersection,
so its membership condition is the conjunction of the two induction hypotheses; Boolean
meet is true exactly when both operands are true. A join is interpreted as union and
Boolean join is true exactly when at least one operand is true. Finally, complement
is interpreted as set complement; a Boolean complement is true exactly when the original
value is not true. These equivalences and the induction hypotheses establish each case.
The argument also applies when there are no satisfying assignments.
-/
theorem BooleanTerm.eval_booleanCoordinate {S : Type u} (R : Set (BooleanEquation S))
    (t : BooleanTerm S) :
    t.eval (booleanCoordinate R) =
      {a : BooleanSatisfyingAssignment R | t.eval a.val = true} := by
  ext a
  change a ∈ t.eval (booleanCoordinate R) ↔ t.eval a.val = true
  induction t with
  | symbol s =>
      rfl
  | bot =>
      simp [BooleanTerm.eval]
  | top =>
      simp [BooleanTerm.eval]
  | compl t ih =>
      simp only [BooleanTerm.eval, Set.mem_compl_iff, ih]
      cases t.eval a.val <;> simp
  | inf t₁ t₂ ih₁ ih₂ =>
      change (a ∈ t₁.eval (booleanCoordinate R) ∧ a ∈ t₂.eval (booleanCoordinate R)) ↔
        (t₁.eval a.val && t₂.eval a.val) = true
      simp only [ih₁, ih₂, Bool.and_eq_true]
  | sup t₁ t₂ ih₁ ih₂ =>
      change (a ∈ t₁.eval (booleanCoordinate R) ∨ a ∈ t₂.eval (booleanCoordinate R)) ↔
        (t₁.eval a.val || t₂.eval a.val) = true
      simp only [ih₁, ih₂, Bool.or_eq_true]

end Paper
