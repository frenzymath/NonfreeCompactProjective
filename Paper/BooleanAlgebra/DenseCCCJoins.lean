import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.CompleteBooleanAlgebra
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.CCCTransfer
import Paper.BooleanAlgebra.CountableDenseJoins
import Paper.BooleanAlgebra.DenseSubalgebra
import Paper.BooleanAlgebra.MaximalFamily

/-!
# The ccc and countable joins over a dense Boolean subalgebra

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.10 and its proof, p. 39.

Density transfers the countable chain condition without a completeness assumption.
If the same ambient order has a least upper bound for every subset, its elements
are countable disjoint joins of positive old elements. A natural-number-indexed
sequence can include zero padding. `IsLUB` expresses these joins without requiring
a complete-lattice instance in the first, unconditional ccc assertion.
-/

namespace Paper.BooleanAlgebra

/-- A dense ccc Boolean subalgebra makes the ambient algebra ccc; if the ambient
algebra is complete, every element is a countable disjoint join of old elements.

Source: Lemma 6.10 and its proof, p. 39 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Completeness is the literal least-upper-bound condition
`∀ S : Set C, ∃ y : C, IsLUB S y`, in the given Boolean order. It is required only
for the second conjunct. Under `[CompleteBooleanAlgebra C]`, it follows from
`isLUB_sSup`, and the two `IsLUB` conclusions mean `sSup M = x` and
`(⨆ n, (a n : C)) = x`, respectively. No countable join in the subalgebra is asserted.

Proof: Given a positive pairwise disjoint set in `C`, density supplies a positive
old element below each member. These chosen elements are pairwise disjoint and
distinct: equality for two distinct indices would put a positive element below
the zero meet of the original members. They form a countable antichain in `A`.
The injection into this chosen set makes the original antichain countable, so `C`
is ccc. This argument does not use completeness.

Now assume completeness and fix `x`. Order by inclusion the sets of positive old
elements below `x` that are pairwise disjoint. The empty set is admissible, and the
union of an inclusion chain is admissible: each pair lies together in a member
of the chain. Zorn's lemma gives a maximal family `M`. Its join `s` exists in `C`
and is at most `x`. If `s < x`, then `x ⊓ sᶜ` is positive, since a zero remainder
would give `x ≤ s`. Density gives a positive old element `b` below that remainder.
It is disjoint from every member of `M`, because they are below `s`, and is not
already in `M`, since that would force `b = ⊥`. Adjoining it contradicts maximality.
Thus `s = x`. The ccc property of `C` makes `M` countable.

Choose an injection from the subtype `M` into `ℕ`. At an index in its range use
the uniquely indexed member of `M`, viewed in `A`; at all remaining indices use
`⊥ : A`. All terms lie below `x` and terms at distinct indices are disjoint.
Every member of `M` occurs, and adding zero does not change the least upper bound,
so the sequence also has join `x`. The empty family gives the all-zero sequence,
covering `x = ⊥` and the subsingleton algebra case.
-/
theorem ccc_and_countable_joins_of_dense_subalgebra {C : Type*} [BooleanAlgebra C]
    (A : BooleanSubalgebra C) (hA : Paper.IsDenseSubalgebra A) (hccc : IsCCC A) :
    IsCCC C ∧
      ((∀ S : Set C, ∃ y : C, IsLUB S y) →
        ∀ x : C,
          (∃ M : Set C, M ⊆ (A : Set C) ∧ M.Countable ∧
            (∀ b ∈ M, ⊥ < b ∧ b ≤ x) ∧ M.PairwiseDisjoint id ∧ IsLUB M x) ∧
          ∃ a : ℕ → A, (∀ n, (a n : C) ≤ x) ∧
            Pairwise (fun m n ↦ Disjoint (a m : C) (a n : C)) ∧
            IsLUB (Set.range (fun n ↦ (a n : C))) x) := by
  classical
  have hC := isCCC_of_dense_subalgebra A hA hccc
  refine ⟨hC, ?_⟩
  intro hcomplete x
  let : SupSet C := ⟨fun S ↦ (hcomplete S).choose⟩
  let : CompleteBooleanAlgebra C :=
    { ‹BooleanAlgebra C›,
      completeLatticeOfSup C (fun S ↦ (hcomplete S).choose_spec) with }
  obtain ⟨⟨M, hMA, hcount, hMb, hMd, hjoin⟩, a, ha_le, ha_disj, ha_join⟩ :=
    exists_countable_disjoint_dense_join hC A hA x
  refine ⟨⟨M, hMA, hcount, hMb, hMd, isLUB_iff_sSup_eq.mpr hjoin⟩,
    a, ha_le, ha_disj, ?_⟩
  rw [← ha_join]
  exact isLUB_iSup

end Paper.BooleanAlgebra
