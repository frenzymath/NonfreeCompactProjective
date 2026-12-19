import Mathlib.Data.Finset.Lattice.Pi
import Mathlib.Data.Fintype.Pi
import Paper.BooleanAlgebra.Presentation

/-!
# A cell zero test for presentation terms

Source: the cell expansion argument of Lemma 2.10 in
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 5--6. This statement uses the
arbitrary-symbol term syntax of Definition 2.15, which is also used by the
coproduct and insertion modules. It introduces no additional term or cell definition.
-/

universe u v

namespace Paper

/-- A presentation term is zero exactly when all its selected signed cells are zero.

Source: Lemma 2.10 of `literature/nonfree_tree_algebra_lecture.pdf`, pp. 5--6,
applied to the arbitrary-symbol syntax of Definition 2.15.

Proof: For an assignment of signs, the cell lies below each indicated signed
input. By structural induction on the term, its meet with the cell is the cell
when its two-valued evaluation is true, and is bottom otherwise. The symbol case
uses the corresponding cell bound; meet and join use their truth tables; and
complement uses relative complementation below the cell. The join of all cells
is top: distribute the finite meet of the identities `b s ∨ ¬b s = 1` over the
two choices at each symbol. Meeting this unit partition with the term expresses
its value as the join of precisely the selected cells. A finite join is zero
exactly when every joinand is zero. Empty symbol sets, repeated input values,
zero cells, and the trivial Boolean algebra are all allowed.
-/
theorem presentationTerm_zero_iff_cells {S : Type u} [Fintype S]
    {B : Type v} [BooleanAlgebra B] (t : BooleanTerm S) (b : S → B) :
    t.eval b = ⊥ ↔ ∀ ε : S → Bool, t.eval ε = true →
      (Finset.univ.inf (fun s ↦ if ε s then b s else (b s)ᶜ)) = ⊥ := by
  classical
  let cell (ε : S → Bool) : B :=
    Finset.univ.inf (fun s ↦ if ε s then b s else (b s)ᶜ)
  have hrestrict (ε : S → Bool) :
      t.eval b ⊓ cell ε = if t.eval ε then cell ε else ⊥ := by
    have hfactor (s : S) : cell ε ≤ if ε s then b s else (b s)ᶜ :=
      Finset.inf_le (Finset.mem_univ s)
    induction t with
    | symbol s =>
        simp only [BooleanTerm.eval]
        by_cases hs : ε s = true
        · simpa [hs] using inf_eq_right.mpr (by simpa [hs] using hfactor s)
        · have hc : cell ε ≤ (b s)ᶜ := by simpa [hs] using hfactor s
          simpa [hs] using le_antisymm ((inf_le_inf_left (b s) hc).trans_eq
            inf_compl_eq_bot) bot_le
    | bot => simp [BooleanTerm.eval]
    | top => simp [BooleanTerm.eval]
    | inf s t hs ht =>
        have heq : (s.eval b ⊓ t.eval b) ⊓ cell ε =
            (s.eval b ⊓ cell ε) ⊓ (t.eval b ⊓ cell ε) := by
          simp [inf_assoc, inf_left_comm]
        simp only [BooleanTerm.eval, heq, hs, ht]
        by_cases hs' : s.eval ε = true <;> by_cases ht' : t.eval ε = true <;>
          simp [hs', ht']
    | sup s t hs ht =>
        simp only [BooleanTerm.eval, inf_sup_right, hs, ht]
        by_cases hs' : s.eval ε = true <;> by_cases ht' : t.eval ε = true <;>
          simp [hs', ht']
    | compl t ht =>
        have heq : (t.eval b)ᶜ ⊓ cell ε = (t.eval b ⊓ cell ε)ᶜ ⊓ cell ε := by
          simp [compl_inf, inf_sup_right]
        simp only [BooleanTerm.eval, heq, ht]
        by_cases ht' : t.eval ε = true
        · simp [ht']
        · simp [Bool.eq_false_of_not_eq_true ht']
  have hunit : Finset.univ.sup cell = (⊤ : B) := by
    apply top_unique
    have hone : (Finset.univ.inf fun s : S ↦
        (Finset.univ : Finset Bool).sup (fun e ↦ if e then b s else (b s)ᶜ)) =
          (⊤ : B) := by
      simp [Fintype.univ_bool]
    rw [← hone, Finset.inf_sup]
    refine Finset.sup_le fun g _ ↦ ?_
    refine Finset.le_sup_of_le
      (Finset.mem_univ (fun s : S ↦ g s (Finset.mem_univ s))) ?_
    exact (Finset.inf_attach Finset.univ
      (fun s : S ↦ if g s (Finset.mem_univ s) then b s else (b s)ᶜ)).le
  have hexpand : t.eval b =
      (Finset.univ.filter (fun ε : S → Bool ↦ t.eval ε = true)).sup cell := by
    calc
      t.eval b = t.eval b ⊓ Finset.univ.sup cell := by rw [hunit, inf_top_eq]
      _ = Finset.univ.sup (fun ε : S → Bool ↦ t.eval b ⊓ cell ε) :=
        Finset.sup_inf_distrib_left _ _ _
      _ = _ := by
        simp_rw [hrestrict]
        rw [Finset.sup_ite]
        simp
  rw [hexpand, Finset.sup_eq_bot_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

end Paper
