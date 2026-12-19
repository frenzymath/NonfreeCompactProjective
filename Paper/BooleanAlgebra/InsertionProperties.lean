import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.CompletionExtension
import Paper.BooleanAlgebra.Regular
import Paper.BooleanAlgebra.InsertionCoordinates
import Paper.BooleanAlgebra.InsertionCCC
import Paper.BooleanAlgebra.InsertionDense

/-!
# Properties of one insertion

This file states Proposition 7.3 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 44--45.  The construction
itself is `Paper.booleanInsertion`; the theorem below records all of the
properties proved for that construction.
-/

universe u

namespace Paper

/--
Proposition 7.3 (Properties of one insertion), pp. 44--45 of
`literature/nonfree_tree_algebra_lecture.pdf`.

For a complete ccc Boolean algebra `C`, an order-dense Boolean subalgebra
`A`, a nontrivial Knaster Boolean algebra `G` with specified generators, and a
chosen maximal disjoint family below `u`, let `I := booleanInsertion p` be the
insertion from Definition 7.1.  The output is ccc; its old map is an injective
Boolean homomorphism preserving every join.  The output dense algebra is order
dense, and the old dense algebra embeds regularly into it.  When `u` is
positive, the inserted factor gives an injective Boolean homomorphism into the
interval below the image of `u`.  In every case the old map identifies the
interval below the complement of `u` with the corresponding complementary
interval in the output.

Proof (postponed to stage 3): if `u = 0`, Definition 7.1 gives the identity
construction, so all assertions reduce to the hypotheses on `C` and `A`; the
inserted-factor assertion is conditional and therefore vacuous.  Suppose
`u > 0`.  The coordinate decomposition identifies the intervals below the
images of `u` and `¬u` with the completion of `(C ↾ u) * G` and with
`C ↾ ¬u`, respectively.  The old interval embedding is regular, so its unique
extension to the chosen completion preserves arbitrary joins.  Combining this
extension with the identity on the complementary coordinate proves that the
old map is a complete Boolean embedding.  The ccc assertions for the old
intervals, the coproduct and its completion, and the finite product give ccc
for the output.  Maximality of the chosen disjoint family gives
`⋁ a_n = u`; density of `A`, the rectangle test in the coproduct, and the local
generators `a_n ∧ x` then give order density of the generated algebra.  A
maximal antichain of `A` remains maximal after the complete old embedding, so
the old dense inclusion is regular.  Finally, the right coproduct factor is a
copy of `G` with relative unit `u`, and the first coordinate is exactly the
old complementary interval.  These arguments include the degenerate cases
`u = 0`, an empty chosen family, and `u = 1` (where the complementary interval
is the one-element interval).
-/
theorem booleanInsertion_properties
    {C G : Type u} [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) :
    let I := booleanInsertion p
    BooleanAlgebra.IsCCC I.Carrier ∧
      BooleanAlgebra.IsJoinPreservingEmbedding I.old ∧
      IsOrderDense (I.dense : Set I.Carrier) ∧
      (∃ j : BoundedLatticeHom p.oldDense I.dense,
        I.dense.subtype.comp j = I.old.comp p.oldDense.subtype ∧
          BooleanAlgebra.IsRegularEmbedding j) ∧
      (⊥ < p.element →
        ∃ j : BoundedLatticeHom G (BooleanInterval (I.old p.element)),
          IsBooleanEmbedding j ∧
            ∀ g : G, (j g : I.Carrier) = I.inserted g) ∧
      (∃ e : BooleanInterval (p.elementᶜ) ≃o
          BooleanInterval (I.old p.elementᶜ),
          ∀ x : BooleanInterval (p.elementᶜ),
            (e x : I.Carrier) = I.old (x : C)) := by
  classical
  dsimp
  by_cases hu : p.element = ⊥
  · let I0 : BooleanInsertion C G :=
      { Carrier := C
        completeBooleanAlgebra := inferInstance
        dense := p.oldDense
        old := BoundedLatticeHom.id C
        inserted := fun _ ↦ ⊥ }
    have hI : booleanInsertion p = I0 := by
      unfold booleanInsertion
      split <;> simp_all [I0]
    rw [hI]
    simp only [I0]
    refine ⟨p.ccc, ?_, p.oldDense_dense, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro a b h
        exact h
      · intro S
        simp
    · refine ⟨BoundedLatticeHom.id p.oldDense, ?_, ?_⟩
      · simp
      · refine ⟨?_, ?_⟩
        · intro a b h
          exact h
        · intro M hM
          simpa using hM
    · intro hp
      have hnot : ¬ (⊥ : C) < p.element := by simpa [hu]
      exact (hnot hp).elim
    · refine ⟨OrderIso.refl _, ?_⟩
      intro x
      rfl
  · let I1 : BooleanInsertion C G :=
      { Carrier := positiveInsertionCarrier C G p.element
        completeBooleanAlgebra := inferInstance
        dense := BooleanSubalgebra.closure
          ((positiveInsertionOldHom C G p.element) '' (p.oldDense : Set C) ∪
            {z | ∃ (n : p.labels) (x : G), x ∈ p.generators ∧
              z = positiveInsertionOldHom C G p.element (p.pieces n) ⊓
                positiveInsertionInserted C G p.element x})
        old := positiveInsertionOldHom C G p.element
        inserted := positiveInsertionInserted C G p.element }
    have hI : booleanInsertion p = I1 := by
      unfold booleanInsertion
      split <;> simp_all [I1]
    rw [hI]
    simp only [I1]
    letI : Nontrivial G := p.nontrivial
    have hpos : (⊥ : C) < p.element := bot_lt_iff_ne_bot.mpr hu
    have hccc := booleanInsertion_isCCC p hu
    rw [hI] at hccc
    have hcoord := positiveInsertion_coordinates (C := C) (G := G) p.element hpos
    dsimp at hcoord
    have hdense := booleanInsertion_dense_regular p hu
    rw [hI] at hdense
    refine ⟨hccc, ?_, hdense.1, hdense.2, ?_, ?_⟩
    · simpa [I1] using hcoord.1
    · intro _
      rcases hcoord.2.2.2.2.2 with ⟨j, hj, hjval⟩
      refine ⟨j, hj, ?_⟩
      intro g
      simpa [I1] using hjval g
    · rcases hcoord.2.2.2.2.1 with ⟨e, heproj, hecomm⟩
      refine ⟨e.symm, ?_⟩
      intro x
      simpa [I1] using hecomm x

end Paper
