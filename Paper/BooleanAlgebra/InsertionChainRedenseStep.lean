import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.InsertionProperties
import Paper.BooleanAlgebra.InsertionParametersExistence
import Paper.BooleanAlgebra.TestFamilyFactorProperties

/-! # Rechoosing a recorded successor's dense algebra

Source: Definitions 7.1 and 7.6 and Proposition 7.3 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 43--49.
-/

namespace Paper

universe u

/-- Rechoosing auxiliary parameters retains the complete carrier and old map
literally, after changing only the designated successor dense algebra.

Source: Definition 7.1, formula (2), and Proposition 7.3, pp. 43--45.
In each branch of Definition 7.1 the complete algebra and old map depend only
on the insertion point. Equal points thus give identical complete structures
and maps. Use the new generated dense algebra, whose density and inclusion of
the new old dense algebra follow from Proposition 7.3.
-/
theorem InsertionChainStep.exists_redense
    {F : TestFamily.{u}} {S T : InsertionStage}
    {γ : F.Index} {f : BoundedLatticeHom S.Carrier T.Carrier}
    (s : InsertionChainStep S T γ f)
    (A : BooleanSubalgebra S.Carrier) (hA : IsOrderDense (A : Set S.Carrier)) :
    ∃ (B : BooleanSubalgebra T.Carrier)
      (t : InsertionChainStep { S with dense := A } { T with dense := B } γ f),
      IsOrderDense (B : Set T.Carrier) ∧
        (∀ a ∈ A, f a ∈ B) ∧
        t.parameters.oldDense = A ∧
        t.parameters.generators = F.GGenerators γ ∧
        t.parameters.element = s.parameters.element := by
  classical
  letI : Nontrivial (F.G γ) := s.parameters.nontrivial
  obtain ⟨p, hpA, hpX, hpu⟩ :=
    exists_insertionParameters A hA s.parameters.ccc s.parameters.knaster
      (F.GGenerators γ) (F.GGenerators_generate γ) s.parameters.element
  have hp := booleanInsertion_properties p
  have hmem : ∀ a ∈ A, (booleanInsertion p).old a ∈ (booleanInsertion p).dense := by
    obtain ⟨j, hj, _⟩ := hp.2.2.2.1
    intro a ha
    have he := congrArg (fun k ↦ k ⟨a, hpA.symm ▸ ha⟩) hj
    exact he ▸ (j ⟨a, hpA.symm ▸ ha⟩).property
  obtain ⟨q, hT, hf⟩ := s
  dsimp only at hpu
  cases hT
  cases hf
  dsimp only at hpA hpX hpu ⊢
  by_cases hu : p.element = ⊥
  · have hq : q.element = ⊥ := hpu.symm.trans hu
    have hz (r : BooleanInsertionParameters S.Carrier (F.G γ)) (hr : r.element = ⊥) :
        booleanInsertion r =
          { Carrier := S.Carrier
            completeBooleanAlgebra := inferInstance
            dense := r.oldDense
            old := BoundedLatticeHom.id S.Carrier
            inserted := fun _ ↦ ⊥ } := by
      unfold booleanInsertion
      rw [dite_eq_left hr]
    rw [hz p hu] at hp hmem
    rw [hz q hq]
    refine ⟨p.oldDense, ⟨p, ?_, ?_⟩, hp.2.2.1, hmem, hpA, hpX, hpu⟩
    · rw [hz p hu]
      rfl
    · apply eq_of_heq
      have he : HEq (booleanInsertion p).old (BoundedLatticeHom.id S.Carrier) := by
        rw [hz p hu]
      apply he.symm.trans
      symm
      exact eqRec_heq_iff.mpr HEq.rfl
  · have hq : q.element ≠ ⊥ := fun hz ↦ hu (hpu.trans hz)
    have hz (r : BooleanInsertionParameters S.Carrier (F.G γ)) (hr : r.element ≠ ⊥) :
        booleanInsertion r =
          { Carrier := positiveInsertionCarrier S.Carrier (F.G γ) r.element
            completeBooleanAlgebra := inferInstance
            dense := BooleanSubalgebra.closure
              ((positiveInsertionOldHom S.Carrier (F.G γ) r.element) ''
                (r.oldDense : Set S.Carrier) ∪
                {z | ∃ (n : r.labels) (x : F.G γ), x ∈ r.generators ∧
                  z = positiveInsertionOldHom S.Carrier (F.G γ) r.element (r.pieces n) ⊓
                    positiveInsertionInserted S.Carrier (F.G γ) r.element x})
            old := positiveInsertionOldHom S.Carrier (F.G γ) r.element
            inserted := positiveInsertionInserted S.Carrier (F.G γ) r.element } := by
      unfold booleanInsertion
      rw [dite_eq_right hr]
    rw [hz p hu] at hp hmem
    rw [hz q hq]
    dsimp only [BooleanInsertion.toStage] at hp hmem ⊢
    generalize huq : q.element = b at hpu ⊢
    generalize hup : p.element = a at hpu hp hmem ⊢
    cases hpu
    refine ⟨_, ⟨p, ?_, ?_⟩, hp.2.2.1, hmem, hpA, hpX, ?_⟩
    · rw [hz p hu]
      dsimp only [BooleanInsertion.toStage]
      rw [hup]
      rfl
    · apply eq_of_heq
      have he : HEq (booleanInsertion p).old
          (positiveInsertionOldHom S.Carrier (F.G γ) b) := by
        rw [hz p hu]
        dsimp only
        rw [hup]
      apply he.symm.trans
      symm
      exact eqRec_heq_iff.mpr HEq.rfl
    · exact hup

end Paper
