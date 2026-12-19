import Paper.BooleanAlgebra.InsertionZeroTest
import Paper.BooleanAlgebra.TermSubstitution

/-! # Comparing two positive insertion terms

Source: the old-entry and copied-factor arguments of Proposition 7.14,
p. 52, using Lemma 7.13, p. 51, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Common syntax gives the same zero test in two positive insertions if
the old inputs together with every used piece satisfy the same zero tests,
piece-label equalities agree, and corresponding signed factor products
vanish together.

Source: Proposition 7.14, p. 52, applying Lemma 7.13, p. 51.
Proof: express the off-piece test and each signed old entry as Boolean
terms in the combined old-and-piece tuple. Apply the old zero-test
hypothesis to those terms. Reindex the used-piece quantifier by the new
slots. Equality of label patterns makes the truth assignments and copy
filters identical; the factor hypothesis then transfers each copy entry.
The two right sides of Lemma 7.13 are equivalent. Empty blocks and repeated
piece labels, copy labels and factor inputs are all retained.
-/
theorem insertion_zero_iff_of_matching_tests
    {C D E K : Type u} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    [BooleanAlgebra E] [Nontrivial E] [BooleanAlgebra K] [Nontrivial K]
    (copies : BooleanCoproductData.{0, u, u} (fun _ : ℕ ↦ E))
    (copies' : BooleanCoproductData.{0, u, u} (fun _ : ℕ ↦ K))
    (p : BooleanInsertionParameters C copies.Carrier)
    (q : BooleanInsertionParameters D copies'.Carrier)
    (hp : ⊥ < p.element) (hq : ⊥ < q.element)
    {r s : ℕ} (t : BooleanTerm (Fin r ⊕ Fin s))
    (z : Fin r → p.oldDense) (w : Fin r → q.oldDense)
    (label : Fin s → p.labels) (label' : Fin s → q.labels)
    (copy : Fin s → ℕ) (x : Fin s → E) (y : Fin s → K)
    (hlabel : ∀ i j, label i = label j ↔ label' i = label' j)
    (hold : ∀ f : BooleanTerm (Fin r ⊕ Fin s),
      f.eval (Sum.elim (fun i ↦ (z i : C)) (fun j ↦ p.pieces (label j))) = ⊥ ↔
      f.eval (Sum.elim (fun i ↦ (w i : D)) (fun j ↦ q.pieces (label' j))) = ⊥)
    (hfactor : ∀ (slots : Finset (Fin s)) (eps : Fin s → Bool),
      slots.inf (fun j ↦ if eps j then x j else (x j)ᶜ) = ⊥ ↔
      slots.inf (fun j ↦ if eps j then y j else (y j)ᶜ) = ⊥) :
    t.eval (Sum.elim (fun i ↦ (booleanInsertion p).old (z i : C))
      (fun j ↦ (booleanInsertion p).old (p.pieces (label j)) ⊓
        (booleanInsertion p).inserted (copies.inclusion (copy j) (x j)))) = ⊥ ↔
    t.eval (Sum.elim (fun i ↦ (booleanInsertion q).old (w i : D))
      (fun j ↦ (booleanInsertion q).old (q.pieces (label' j)) ⊓
        (booleanInsertion q).inserted (copies'.inclusion (copy j) (y j)))) = ⊥ := by
  classical
  let oldZero : BooleanTerm (Fin r ⊕ Fin s) :=
    t.substitute (Sum.elim (fun i ↦ .symbol (.inl i)) (fun _ ↦ .bot))
  let usedPieces : BooleanTerm (Fin r ⊕ Fin s) :=
    .supList (Finset.univ.toList.map (fun j : Fin s ↦ .symbol (.inr j)))
  have hoff := hold (.inf oldZero (.compl usedPieces))
  dsimp only [oldZero, usedPieces] at hoff
  simp only [BooleanTerm.eval, BooleanTerm.eval_substitute,
    BooleanTerm.eval_supList_finset] at hoff
  have hzero (V : Type u) [BooleanAlgebra V] (a : Fin r → V) (b : Fin s → V) :
      (fun k ↦ (Sum.elim (fun i ↦ BooleanTerm.symbol (.inl i))
        (fun _ : Fin s ↦ BooleanTerm.bot) k).eval (Sum.elim a b)) =
        Sum.elim a (fun _ ↦ ⊥) := by
    funext k
    cases k <;> rfl
  rw [hzero, hzero] at hoff
  have hrect (j : Fin s) (eps : Fin r → Bool) :=
    hold (.inf (.symbol (.inr j))
      (.infList (Finset.univ.toList.map
        (fun i : Fin r ↦ if eps i then .symbol (.inl i)
          else .compl (.symbol (.inl i))))))
  have hrect' (j : Fin s) (eps : Fin r → Bool) :
      p.pieces (label j) ⊓ Finset.univ.inf
        (fun i ↦ if eps i then (z i : C) else (z i : C)ᶜ) = ⊥ ↔
      q.pieces (label' j) ⊓ Finset.univ.inf
        (fun i ↦ if eps i then (w i : D) else (w i : D)ᶜ) = ⊥ := by
    have heval (V : Type u) [BooleanAlgebra V] (v : Fin r → V) (c : Fin s → V)
        (i : Fin r) :
        (if eps i then BooleanTerm.symbol (.inl i)
          else .compl (.symbol (.inl i))).eval (Sum.elim v c) =
          if eps i then v i else (v i)ᶜ := by
      split <;> rfl
    simpa only [BooleanTerm.eval, BooleanTerm.eval_infList_finset,
      Sum.elim_inr, heval] using hrect j eps
  have ht := insertion_zero_iff copies p hp t z label copy x
  have ht' := insertion_zero_iff copies' q hq t w label' copy y
  dsimp only at ht ht'
  rw [ht, ht']
  rw [Finset.sup_image, Finset.sup_image]
  apply and_congr hoff
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro eps
  apply forall_congr'
  intro tau
  have hfilter : (Finset.univ.filter (fun i ↦ label i = label j)) =
      (Finset.univ.filter (fun i ↦ label' i = label' j)) := by
    ext i
    simp only [Finset.mem_filter, hlabel]
  have hbits : (fun i ↦ if label i = label j then tau i else false) =
      (fun i ↦ if label' i = label' j then tau i else false) := by
    funext i
    simp only [hlabel]
  rw [hbits, hfilter]
  apply imp_congr Iff.rfl
  apply or_congr (hrect' j eps)
  apply exists_congr
  intro m
  apply and_congr Iff.rfl
  have hfilter' : (Finset.univ.filter (fun i ↦ label i = label j ∧ copy i = m)) =
      (Finset.univ.filter (fun i ↦ label' i = label' j ∧ copy i = m)) := by
    ext i
    simp only [Finset.mem_filter, hlabel]
  rw [hfilter']
  exact hfactor _ tau

end Paper
