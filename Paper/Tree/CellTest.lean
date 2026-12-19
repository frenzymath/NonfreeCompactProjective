import Paper.Tree.CellTypeTransfer
import Paper.BooleanAlgebra.FinitePresentationTerms
import Paper.BooleanAlgebra.RelabelEvaluation
import Paper.BooleanAlgebra.PresentationCellZero

/-!
# The tree-algebra cell test

Source: Lemma 3.14, Section 3.5, pages 16–17 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The forced set of a finite signed cell determines whether that cell is nonzero. The second
part of the lemma says that equal quantifier-free types of node tuples give the same Boolean
equations on the corresponding generators. Tuples may have any index type: each Boolean
equation uses only finitely many positions. The two trees may have different label sets and
live in different universes.
-/

namespace Paper

universe u v w

/-- A signed tree cell is nonzero exactly when its negative nodes avoid the forced set and
no positive branch has both forbidden restrictions in that set at any natural level.

Source: Lemma 3.14 (Cell test), Section 3.5, page 16 of
`literature/nonfree_tree_algebra_lecture.pdf`. The finite disjoint sets are those of
Definition 3.13. The first condition is `N ∩ T(P) = ∅`; the second is the paper's explicit
alternative between the first and second restrictions, at every level.

Proof: The cell lies below each positive generator and below the complement of each negative
generator. The first tree relation makes it lie below every generator in `T(P)`. If a negative
node belongs to `T(P)`, the cell therefore lies below a generator and its complement and is
zero. If both forbidden restrictions of a positive branch belong to `T(P)`, the cell lies
below the meet of that branch generator with both restriction generators. The second tree
relation makes this meet zero. Thus a nonzero cell satisfies both conditions.

Conversely, assign one exactly to `T(P)`. Every branch in `T(P)` already belongs to `P`,
because all added restrictions have finite length. Such a branch has all its zeroth
restrictions in `T(P)`, and the second condition leaves at least one of its other restrictions
at each level at value zero. Relations on branches assigned zero hold automatically. This
assignment satisfies precisely the tree relations and, by the first condition, is zero on
`N`. Use a universe lift of the two-element Boolean algebra when applying the presentation's
universal property. The extending Boolean homomorphism sends the finite meet defining the
cell to one, including for an empty meet, whereas it sends bottom to zero. Hence the cell
is nonzero. No branch existence or nontriviality hypothesis on the tree algebra is assumed.
-/
theorem Tree.cell_nonzero_iff {L : Set (Ordinal.{u})} (I : Tree L)
    (P N : Finset I.Node) (hPN : Disjoint P N) :
    I.signedCell P N ≠ ⊥ ↔
      (∀ z ∈ N, z ∉ I.forcedSet P) ∧
      ∀ η ∈ P, η.length = Ordinal.omega0 → ∀ i : ℕ,
        η.restrict i 1 ∉ I.forcedSet P ∨ η.restrict i 2 ∉ I.forcedSet P := by
  exact I.cell_nonzero_iff_total P N

/-- Equal quantifier-free types of node tuples give the same Boolean equations on generators.

Source: the consequence and the paragraph "Dependence on the type" in Lemma 3.14,
Section 3.5, pages 16–17 of `literature/nonfree_tree_algebra_lecture.pdf`.
`BooleanEquation ι` is the existing finite Boolean syntax in positions named by `ι`, from
Definition 2.15; the index type itself need not be finite. The type comparison uses the
parameter-free `Tree.qftp` from Definition 3.6 in the common tree language.

Proof: Fix a finite sign list on corresponding tuple positions. Equality of quantifier-free
types preserves every repeated-entry equality. If equal entries receive opposite signs,
both cells are zero. Otherwise identify repetitions with the same sign to obtain disjoint
finite positive and negative node sets on each side. For any tree term `t`, membership of
its value in the forced set means that `t` equals a positive tuple entry, or that a positive
entry is a branch and `t` equals one of its zeroth restrictions. Each individual equality
and branch predicate is a quantifier-free test. Equality of types preserves all these tests,
including each natural restriction level, and therefore preserves forced-set membership.
Apply this to every negative entry and to the first and second restrictions at every level
of every positive branch. The two conditions of `Tree.cell_nonzero_iff` consequently agree
on the two sides, so corresponding cells vanish together.

An equation contains only finitely many symbols, even if the tuple index type is infinite.
Restrict its two terms to their common finite set of occurring symbols; structural induction
on the terms shows that evaluation is unchanged. Apply the finite cell zero test
`presentationTerm_zero_iff_cells` to the symmetric-difference term
`(lhs ⊓ rhsᶜ) ⊔ (rhs ⊓ lhsᶜ)`. This term is zero exactly when the equation holds. Its
two-valued evaluation selects exactly the sign lists on which the two sides differ, so the
equation holds exactly when all those cells are zero. The selected sign lists depend only
on the syntax, and corresponding cells vanish together. Thus the equation has the same
truth value in both tree algebras. Empty tuples, constant equations, and repeated tuple
entries are included.
-/
theorem Tree.equation_iff_of_qftp_eq {L : Set (Ordinal.{u})} {M : Set (Ordinal.{v})}
    (I : Tree L) (J : Tree M) {ι : Type w} (a : ι → I.Node) (b : ι → J.Node)
    (h : Tree.qftp a = Tree.qftp b) (e : BooleanEquation ι) :
    e.Satisfies (fun i ↦ I.generator (a i)) ↔
      e.Satisfies (fun i ↦ J.generator (b i)) := by
  classical
  let t : BooleanTerm ι :=
    .sup (.inf e.lhs (.compl e.rhs)) (.inf e.rhs (.compl e.lhs))
  obtain ⟨R, hR, f, r, hr⟩ := t.exists_finite_relabel
  let := hR
  have hz : t.eval (fun i ↦ I.generator (a i)) = ⊥ ↔
      t.eval (fun i ↦ J.generator (b i)) = ⊥ := by
    rw [← hr, BooleanTerm.eval_relabel, BooleanTerm.eval_relabel,
      presentationTerm_zero_iff_cells, presentationTerm_zero_iff_cells]
    exact forall_congr' (fun eps ↦ imp_congr Iff.rfl
      (Tree.signedProduct_zero_iff_of_qftp_eq I J a b h f eps))
  simpa only [BooleanEquation.Satisfies, t, BooleanTerm.eval, ← sdiff_eq, ← symmDiff_def,
    symmDiff_eq_bot] using hz

end Paper
