import Mathlib.Order.BooleanAlgebra.Basic
import Paper.BooleanAlgebra.FiniteTerms

/-!
# Restricting a Boolean term to a signed cell

Source: the restriction argument in the proof of Lemma 2.10 of
`literature/nonfree_tree_algebra_lecture.pdf`, p. 6.
-/

namespace Paper

/-- On a signed cell, a term has the truth value prescribed by its sign assignment.

Source: the proof of Lemma 2.10 of `literature/nonfree_tree_algebra_lecture.pdf`, p. 6.

Proof: A cell lies below every signed factor. Thus a variable restricted to the cell
is the cell at a true sign and bottom at a false sign. The two constants have the
same property. Induct on the syntax of a term. Distributivity and associativity
reduce meet and join to their truth tables on bottom and the cell. Relative
complementation exchanges bottom and the cell, because the complement of `x ⊓ c`
below `c` is `xᶜ ⊓ c`. No cell is assumed nonzero.
-/
theorem BooleanTerm.eval_inf_finiteSignedCell {B : Type*} [BooleanAlgebra B] {r : ℕ}
    (t : FiniteBooleanTerm r) (b : Fin r → B) (ε : Fin r → Bool) :
    t.eval b ⊓ finiteSignedCell b ε = if t.eval ε then finiteSignedCell b ε else ⊥ := by
  have hfactor (i : Fin r) :
      finiteSignedCell b ε ≤ if ε i then b i else (b i)ᶜ :=
    Finset.inf_le (Finset.mem_univ i)
  induction t with
  | symbol i =>
      simp only [BooleanTerm.eval]
      by_cases hi : ε i = true
      · simpa [hi] using inf_eq_right.mpr (by simpa [hi] using hfactor i)
      · have hc : finiteSignedCell b ε ≤ (b i)ᶜ := by simpa [hi] using hfactor i
        simpa [hi] using le_antisymm ((inf_le_inf_left (b i) hc).trans_eq
          (inf_compl_eq_bot)) bot_le
  | bot => simp [BooleanTerm.eval]
  | top => simp [BooleanTerm.eval]
  | inf s t hs ht =>
      have heq : (s.eval b ⊓ t.eval b) ⊓ finiteSignedCell b ε =
          (s.eval b ⊓ finiteSignedCell b ε) ⊓ (t.eval b ⊓ finiteSignedCell b ε) := by
        simp [inf_assoc, inf_left_comm, inf_comm]
      simp only [BooleanTerm.eval, heq, hs, ht]
      by_cases hs' : s.eval ε = true <;> by_cases ht' : t.eval ε = true <;>
        simp [hs', ht']
  | sup s t hs ht =>
      simp only [BooleanTerm.eval, inf_sup_right, hs, ht]
      by_cases hs' : s.eval ε = true <;> by_cases ht' : t.eval ε = true <;>
        simp [hs', ht']
  | compl t ht =>
      have heq : (t.eval b)ᶜ ⊓ finiteSignedCell b ε =
          (t.eval b ⊓ finiteSignedCell b ε)ᶜ ⊓ finiteSignedCell b ε := by
        simp [compl_inf, inf_sup_right]
      simp only [BooleanTerm.eval, heq, ht]
      by_cases ht' : t.eval ε = true
      · simp [ht']
      · have hf : t.eval ε = false := Bool.eq_false_of_not_eq_true ht'
        simp [hf]

end Paper
