import Mathlib.Data.Finset.Lattice.Pi
import Mathlib.Data.Fintype.Pi
import Paper.BooleanAlgebra.FiniteCellRestriction
import Paper.BooleanAlgebra.FiniteTerms

/-!
# Expansion of Boolean terms into signed cells

Source: Lemma 2.10 and Example 2.11 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 5–6.

For a finite tuple in a Boolean algebra, the signed cells form a disjoint partition
of the unit. A Boolean term is the join of exactly the cells on which its
two-valued evaluation is true. The final conjunct records the nonzero-cell
consequence used in Example 2.11.
-/

namespace Paper

/-- Lemma 2.10 (Expansion into cells), with the nonzero-cell consequence from
Example 2.11.

Source: Lemma 2.10 and Example 2.11 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 5–6.

Proof: Every cell lies below each of its signed factors. If two sign lists differ,
choose a slot where they differ. The meet of their cells is below the meet of the
input at that slot with its complement, in one order or the other, hence is bottom.
The join of all cells is the expansion of the finite meet of `b i ⊔ (b i)ᶜ`.
To justify the expansion, induct on the tuple length. Appending an input `x` pairs
an old cell `d` with `d ⊓ x` and `d ⊓ xᶜ`, whose join is `d`. The empty tuple has
exactly one sign list, and its cell is top. Thus the join is top for every length.

Fix a sign list and write `c` for its cell. Meeting with `c` preserves meet and
join by the distributive lattice laws. It sends bottom to bottom and top to `c`.
It also preserves complement with its relative meaning below `c`, since
`c ⊓ (x ⊓ c)ᶜ = c ⊓ (xᶜ ⊔ cᶜ) = c ⊓ xᶜ`.
If the sign at a slot is true, then `c ≤ b i`, so `b i ⊓ c = c`. If the sign is
false, then `c ≤ (b i)ᶜ`, so `b i ⊓ c = ⊥`. Structural induction on a term now
shows that its meet with `c` is `c` when its evaluation on the sign list is true,
and bottom otherwise. For meet and join the four cases are their truth tables
on bottom and `c`; for complement, relative complementation exchanges bottom
and `c`. This remains valid when `c = ⊥`, since no equality of bits is inferred
from equality of values in that interval.

Meet the unit partition with the term and distribute over its finite join.
The preceding restriction calculation replaces each joinand by its cell or by
bottom according to the two-valued evaluation. Deleting bottom joinands gives
the filtered join, including bottom when the filtered index set is empty.
If the term value is nonbottom, some joinand in this finite expansion is
nonbottom, and each joinand is below the join. This gives the last conjunct.
The argument allows repeated inputs and the empty tuple, even in a trivial algebra.
-/
theorem finiteExpansionIntoCells {B : Type*} [BooleanAlgebra B] {r : ℕ}
    (b : Fin r → B) :
    (∀ ε δ : Fin r → Bool, ε ≠ δ →
      finiteSignedCell b ε ⊓ finiteSignedCell b δ = (⊥ : B)) ∧
    (Finset.univ.sup (fun ε : Fin r → Bool ↦ finiteSignedCell b ε) = (⊤ : B)) ∧
    (∀ t : FiniteBooleanTerm r,
      t.eval b =
        (Finset.univ.filter (fun ε : Fin r → Bool ↦ t.eval ε = true)).sup
          (fun ε ↦ finiteSignedCell b ε)) ∧
    (∀ t : FiniteBooleanTerm r, t.eval b ≠ (⊥ : B) →
      ∃ ε : Fin r → Bool,
        t.eval ε = true ∧ finiteSignedCell b ε ≠ (⊥ : B) ∧ finiteSignedCell b ε ≤ t.eval b) := by
  classical
  have hunit :
      Finset.univ.sup (fun ε : Fin r → Bool ↦ finiteSignedCell b ε) = (⊤ : B) := by
    apply top_unique
    have hone : (Finset.univ.inf fun i : Fin r ↦
        (Finset.univ : Finset Bool).sup (fun e ↦ if e then b i else (b i)ᶜ)) = (⊤ : B) := by
      simp [Fintype.univ_bool]
    rw [← hone, Finset.inf_sup]
    refine Finset.sup_le fun g _ ↦ ?_
    refine Finset.le_sup_of_le
      (Finset.mem_univ (fun i : Fin r ↦ g i (Finset.mem_univ i))) ?_
    exact (Finset.inf_attach Finset.univ
      (fun i : Fin r ↦ if g i (Finset.mem_univ i) then b i else (b i)ᶜ)).le
  have hdisjoint (ε δ : Fin r → Bool) (h : ε ≠ δ) :
      finiteSignedCell b ε ⊓ finiteSignedCell b δ = (⊥ : B) := by
    obtain ⟨i, hi⟩ : ∃ i, ε i ≠ δ i := Function.ne_iff.mp h
    have hε : finiteSignedCell b ε ≤ if ε i then b i else (b i)ᶜ :=
      Finset.inf_le (Finset.mem_univ i)
    have hδ : finiteSignedCell b δ ≤ if δ i then b i else (b i)ᶜ :=
      Finset.inf_le (Finset.mem_univ i)
    apply bot_unique
    refine (inf_le_inf hε hδ).trans ?_
    by_cases he : ε i = true <;> by_cases hd : δ i = true
    · exact (hi (he.trans hd.symm)).elim
    · simp [he, hd]
    · simp [he, hd]
    · have he' := Bool.eq_false_of_not_eq_true he
      have hd' := Bool.eq_false_of_not_eq_true hd
      exact (hi (he'.trans hd'.symm)).elim
  have hexpand (t : FiniteBooleanTerm r) :
      t.eval b =
        (Finset.univ.filter (fun ε : Fin r → Bool ↦ t.eval ε = true)).sup
          (fun ε ↦ finiteSignedCell b ε) := by
    calc
      t.eval b = t.eval b ⊓ Finset.univ.sup (fun ε : Fin r → Bool ↦ finiteSignedCell b ε) := by
        rw [hunit, inf_top_eq]
      _ = Finset.univ.sup (fun ε : Fin r → Bool ↦ t.eval b ⊓ finiteSignedCell b ε) :=
        Finset.sup_inf_distrib_left _ _ _
      _ = _ := by
        simp_rw [BooleanTerm.eval_inf_finiteSignedCell]
        rw [Finset.sup_ite]
        simp
  refine ⟨hdisjoint, hunit, hexpand, ?_⟩
  intro t ht
  have hn :
      (Finset.univ.filter (fun ε : Fin r → Bool ↦ t.eval ε = true)).sup
        (fun ε ↦ finiteSignedCell b ε) ≠ (⊥ : B) := by
    rwa [← hexpand t]
  obtain ⟨ε, hε, hne⟩ : ∃ ε ∈ Finset.univ.filter
      (fun ε : Fin r → Bool ↦ t.eval ε = true), finiteSignedCell b ε ≠ (⊥ : B) := by
    simpa only [ne_eq, Finset.sup_eq_bot_iff, not_forall, not_imp, exists_prop] using hn
  refine ⟨ε, (Finset.mem_filter.mp hε).2, hne, ?_⟩
  rw [hexpand t]
  exact Finset.le_sup hε

end Paper
