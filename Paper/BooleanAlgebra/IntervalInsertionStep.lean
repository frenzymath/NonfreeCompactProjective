import Paper.BooleanAlgebra.InsertionInterval
import Paper.BooleanAlgebra.InsertionParametersExistence
import Paper.BooleanAlgebra.CCCEmbedding
import Paper.BooleanAlgebra.DenseSubalgebra

/-! # Inserting with a newly chosen dense algebra in a relative interval

Source: Lemma 7.19 and the successor construction of Proposition 7.21,
printed pp. 55--57 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A relative insertion can use any dense algebra of the old interval while
retaining the prescribed generators and its actual old interval map.

Source: Lemma 7.19 and Proposition 7.21, pp. 55--57.

Proof: the old interval inherits ccc by its injective meet- and bottom-preserving
inclusion. Choose insertion parameters at the relative point `c ∧ u` with the
given dense algebra and the old factor's generators. If the relative point is
zero, the new insertion is idle, and Lemma 7.19 identifies its carrier and old
map with the actual new interval. At a positive point both the new insertion
and Lemma 7.19 use the same positive insertion formula, so invert that lemma's
isomorphism. If `c = 0`, both intervals and the idle output are singletons;
the unique map commutes with the bottom-preserving old map. -/
theorem exists_interval_insertion_step {C G : Type u}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) (c : C)
    (D : BooleanSubalgebra (BooleanInterval c)) (hD : IsDenseSubalgebra D) :
    ∃ (q : BooleanInsertionParameters (BooleanInterval c) G)
      (e : (booleanInsertion q).Carrier ≃o
        BooleanInterval ((booleanInsertion p).old c)),
      q.oldDense = D ∧ q.generators = p.generators ∧
        q.element = (⟨c ⊓ p.element, inf_le_left⟩ : BooleanInterval c) ∧
        ∀ a : BooleanInterval c,
          (e ((booleanInsertion q).old a) : (booleanInsertion p).Carrier) =
            (booleanInsertion p).old (a : C) := by
  classical
  have : Nontrivial G := p.nontrivial
  have hccc : BooleanAlgebra.IsCCC (BooleanInterval c) :=
    BooleanAlgebra.isCCC_of_injective_inf_bot
      (fun a : BooleanInterval c ↦ (a : C)) Subtype.val_injective rfl
      (fun _ _ ↦ rfl) p.ccc
  obtain ⟨q, hqD, hqG, hqv⟩ := exists_insertionParameters D hD hccc
    p.knaster p.generators p.generators_generate
    (⟨c ⊓ p.element, inf_le_left⟩ : BooleanInterval c)
  refine ⟨q, ?_⟩
  suffices H : ∃ e : (booleanInsertion q).Carrier ≃o
      BooleanInterval ((booleanInsertion p).old c),
      ∀ a : BooleanInterval c,
        (e ((booleanInsertion q).old a) : (booleanInsertion p).Carrier) =
          (booleanInsertion p).old (a : C) by
    obtain ⟨e, he⟩ := H
    exact ⟨e, hqD, hqG, hqv, he⟩
  by_cases hv : c ⊓ p.element = ⊥
  · have hqzero : q.element = ⊥ := hqv.trans (Subtype.ext hv)
    have hq : booleanInsertion q =
        { Carrier := BooleanInterval c
          completeBooleanAlgebra := inferInstance
          dense := q.oldDense
          old := BoundedLatticeHom.id _
          inserted := fun _ ↦ ⊥ } := by
      unfold booleanInsertion
      exact dite_eq_left hqzero
    rw [hq]
    by_cases hc : c = ⊥
    · subst c
      have hbot : (booleanInsertion p).old ⊥ = ⊥ := map_bot _
      rw [hbot]
      let e : BooleanInterval (⊥ : C) ≃o
          BooleanInterval (⊥ : (booleanInsertion p).Carrier) :=
        { toFun := fun _ ↦ ⊥
          invFun := fun _ ↦ ⊥
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_rel_iff' := by
            intro a b
            exact iff_of_true bot_le (le_of_eq (Subsingleton.elim a b)) }
      refine ⟨e, ?_⟩
      intro a
      have ha : a = ⊥ := Subsingleton.elim _ _
      rw [ha]
      exact (map_bot _).symm
    · exact (booleanInsertion_interval p c (bot_lt_iff_ne_bot.mpr hc)).1 hv
  · have hqnonzero : q.element ≠ ⊥ := by
      intro hz
      exact hv (congrArg Subtype.val (hqv.symm.trans hz))
    have hq : booleanInsertion q =
        { Carrier := positiveInsertionCarrier (BooleanInterval c) G q.element
          completeBooleanAlgebra := inferInstance
          dense := BooleanSubalgebra.closure
            ((positiveInsertionOldHom (BooleanInterval c) G q.element) ''
                (q.oldDense : Set (BooleanInterval c)) ∪
              {z | ∃ (n : q.labels) (x : G), x ∈ q.generators ∧
                z = positiveInsertionOldHom (BooleanInterval c) G q.element (q.pieces n) ⊓
                  positiveInsertionInserted (BooleanInterval c) G q.element x})
          old := positiveInsertionOldHom (BooleanInterval c) G q.element
          inserted := positiveInsertionInserted (BooleanInterval c) G q.element } := by
      unfold booleanInsertion
      exact dite_eq_right hqnonzero
    rw [hq]
    dsimp only
    rw [hqv]
    have hc : ⊥ < c := (bot_lt_iff_ne_bot.mpr hv).trans_le inf_le_left
    obtain ⟨e, he⟩ := (booleanInsertion_interval p c hc).2 (bot_lt_iff_ne_bot.mpr hv)
    refine ⟨e.symm, ?_⟩
    intro a
    have h := congrArg e.symm (he a)
    change (e.symm (positiveInsertionOld (BooleanInterval c) G _ a) :
      (booleanInsertion p).Carrier) = _
    simpa only [OrderIso.symm_apply_apply] using congrArg Subtype.val h.symm

end Paper
