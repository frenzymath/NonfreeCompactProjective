import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prefix sums over a finite ordered set

Auxiliary arithmetic for the slot enumeration in Lemma 4.20 of
`literature/nonfree_tree_algebra_lecture.pdf`, p. 34.
The proofs are elementary inductions on the length of the finite family.
-/

namespace Paper.FinitePrefix

open scoped BigOperators

/-- The sum of the entries strictly before `i`, in the natural `Fin` order. -/
def finPrefix {n : Nat} (f : Fin n → Nat) (i : Fin n) : Nat :=
  ∑ j : Fin i, f (Fin.castLE (Nat.le_of_lt i.isLt) j)

/-- A prefix through one entry is bounded by the full sum. -/
lemma fin_sum_prefix_add_le {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    (∑ j : Fin i, f (Fin.castLE (Nat.le_of_lt i.isLt) j)) + f i ≤ ∑ j : Fin n, f j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ ?_ i
      · change 0 + f 0 ≤ ∑ j : Fin (n + 1), f j
        rw [Fin.sum_univ_succ]
        simp
      · intro i
        have h := ih (fun j : Fin n => f j.succ) i
        have h' := Nat.add_le_add_left h (f 0)
        simpa [Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm] using h'

/-- If `i < j`, the prefix before `j` includes the whole prefix through `i`. -/
lemma fin_prefix_le_prefix {n : Nat} (f : Fin n → Nat) (i j : Fin n) (hij : i < j) :
    finPrefix f i + f i ≤ finPrefix f j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j =>
              change 0 + f 0 ≤ finPrefix f j.succ
              unfold finPrefix
              simp [Fin.sum_univ_succ]
      | succ i =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j =>
              have htail : i < j := Fin.succ_lt_succ_iff.mp hij
              have h := ih (fun k : Fin n => f k.succ) i j htail
              have h' := Nat.add_le_add_left h (f 0)
              simpa [finPrefix, Fin.sum_univ_succ, add_assoc, add_left_comm, add_comm] using h'

end Paper.FinitePrefix
