import Paper.BooleanAlgebra.FiniteExpansion

/-! # Equations determined by signed-cell zero tests

Source: Lemma 2.10, p. 6 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

private noncomputable def meetTerm : {n : Nat} → List (FiniteBooleanTerm n) → FiniteBooleanTerm n
  | _, [] => .top
  | _, t :: ts => .inf t (meetTerm ts)
/-- A finite Boolean term for the signed cell of a tuple (Definition 2.8, p. 6). -/
noncomputable def finiteCellTerm {n : Nat} (ε : Fin n → Bool) : FiniteBooleanTerm n :=
  meetTerm ((Finset.univ : Finset (Fin n)).toList.map
    (fun i => if ε i then .symbol i else .compl (.symbol i)))
private theorem meetTerm_eval {B : Type*} [BooleanAlgebra B] {n : Nat}
    (ts : List (FiniteBooleanTerm n)) (b : Fin n → B) :
    (meetTerm ts).eval b = ts.foldr (fun t z => t.eval b ⊓ z) ⊤ := by
  induction ts with
  | nil => simp only [meetTerm, BooleanTerm.eval, List.foldr_nil]
  | cons t ts ih => simp only [meetTerm, BooleanTerm.eval, List.foldr_cons, ih]
/-- The cell term evaluates to the signed cell, including the empty meet.

Source: Definition 2.8, p. 6. Evaluation commutes with the recursive list meet;
the list enumerates precisely the finite set of variable positions. -/
theorem finiteCellTerm_eval {B : Type*} [BooleanAlgebra B] {n : Nat}
    (b : Fin n → B) (ε : Fin n → Bool) :
    (finiteCellTerm ε).eval b = finiteSignedCell b ε := by
  classical
  unfold finiteCellTerm finiteSignedCell
  rw [meetTerm_eval, ← List.foldr_map, List.foldr_inf_eq_inf_toFinset]
  rw [List.map_map]
  have hmap (i : Fin n) :
      (if ε i then (BooleanTerm.symbol i) else (BooleanTerm.compl (BooleanTerm.symbol i))).eval b =
        if ε i then b i else (b i)ᶜ := by
    by_cases h : ε i <;> simp [h, BooleanTerm.eval]
  have hto (f : Fin n → B) :
      (Finset.univ.toList.map f).toFinset = Finset.univ.image f := by
    ext z; simp
  rw [hto, Finset.inf_image]
  apply Finset.inf_congr rfl
  intro i hi
  exact hmap i

/-- An equation holds exactly when every cell on which its truth values differ is zero.

Source: Lemma 2.10, p. 6. Restrict an equality to each signed cell; if its two
bits differ, that cell must be zero. Conversely expand both terms into cells.
Every cell selected by just one term is zero, while the common cells occur on
both sides. The proof also applies to zero cells and the empty tuple. -/
theorem finiteEquation_iff_cells_zero {B : Type*} [BooleanAlgebra B] {n : Nat}
    (b : Fin n → B) (t t' : FiniteBooleanTerm n) :
    t.eval b = t'.eval b ↔
      ∀ ε : Fin n → Bool, t.eval ε ≠ t'.eval ε → finiteSignedCell b ε = ⊥ := by
  classical
  constructor
  · intro he ε hd
    have hcell : finiteSignedCell b ε = ⊥ := by
      by_contra hn
      have h₁ := BooleanTerm.eval_inf_finiteSignedCell t b ε
      have h₂ := BooleanTerm.eval_inf_finiteSignedCell t' b ε
      rw [he] at h₁
      have heq : (if t.eval ε then finiteSignedCell b ε else ⊥) =
          (if t'.eval ε then finiteSignedCell b ε else ⊥) := h₁.symm.trans h₂
      by_cases ht : t.eval ε = true <;> by_cases ht' : t'.eval ε = true
      · exact hd (ht.trans ht'.symm)
      · exact hn (by simpa [ht, ht'] using heq)
      · exact hn (by simpa [ht, ht'] using heq.symm)
      · exact hd ((Bool.eq_false_of_not_eq_true ht).trans
          (Bool.eq_false_of_not_eq_true ht').symm)
    exact hcell
  · intro hz
    rw [finiteExpansionIntoCells b |>.2.2.1 t, finiteExpansionIntoCells b |>.2.2.1 t']
    apply le_antisymm
    · refine Finset.sup_le fun ε hε => ?_
      by_cases htruth : t'.eval ε = true
      · exact Finset.le_sup (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hε).1, htruth⟩)
      · have hdiff : t.eval ε ≠ t'.eval ε := by
          intro heq
          exact htruth (heq.symm.trans (Finset.mem_filter.mp hε).2)
        rw [hz ε hdiff]
        exact bot_le
    · refine Finset.sup_le fun ε hε => ?_
      by_cases htruth : t.eval ε = true
      · exact Finset.le_sup (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hε).1, htruth⟩)
      · have hdiff : t.eval ε ≠ t'.eval ε := by
          intro heq
          exact htruth (heq.trans (Finset.mem_filter.mp hε).2)
        rw [hz ε hdiff]
        exact bot_le


end Paper
