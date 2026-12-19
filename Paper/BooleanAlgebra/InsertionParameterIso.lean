import Paper.BooleanAlgebra.Insertion

/-!
# Changing the auxiliary parameters of an insertion

Source: Definition 7.1, formula (2), printed pp. 42--43 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Changing the dense algebra, generators, or disjoint family does not change
the complete insertion algebra, its old map, or its inserted-factor map when
the insertion point is fixed.

Source: Definition 7.1, formula (2), printed pp. 42--43 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: in the zero branch both carriers are the old complete algebra and both
maps are respectively the identity and the constant bottom map. In the positive
branch the carrier and maps are the same displayed product and coordinate maps;
only the designated dense subalgebra uses the auxiliary parameters.
-/
theorem booleanInsertion_parameter_iso
    {C G : Type u} [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p q : BooleanInsertionParameters C G) (h : p.element = q.element) :
    ∃ e : (booleanInsertion p).Carrier ≃o (booleanInsertion q).Carrier,
      (∀ c, e ((booleanInsertion p).old c) = (booleanInsertion q).old c) ∧
        ∀ g, e ((booleanInsertion p).inserted g) = (booleanInsertion q).inserted g := by
  classical
  by_cases hp : p.element = ⊥
  · have hq : q.element = ⊥ := h.symm.trans hp
    have hz (r : BooleanInsertionParameters C G) (hr : r.element = ⊥) :
        booleanInsertion r =
          { Carrier := C
            completeBooleanAlgebra := inferInstance
            dense := r.oldDense
            old := BoundedLatticeHom.id C
            inserted := fun _ ↦ ⊥ } := by
      unfold booleanInsertion
      split <;> simp_all
    rw [hz p hp, hz q hq]
    exact ⟨OrderIso.refl C, (fun _ ↦ rfl), (fun _ ↦ rfl)⟩
  · have hq : q.element ≠ ⊥ := fun hq ↦ hp (h.trans hq)
    have hz (r : BooleanInsertionParameters C G) (hr : r.element ≠ ⊥) :
        booleanInsertion r =
          { Carrier := positiveInsertionCarrier C G r.element
            completeBooleanAlgebra := inferInstance
            dense := BooleanSubalgebra.closure
              ((positiveInsertionOldHom C G r.element) '' (r.oldDense : Set C) ∪
                {z | ∃ (n : r.labels) (x : G), x ∈ r.generators ∧
                  z = positiveInsertionOldHom C G r.element (r.pieces n) ⊓
                    positiveInsertionInserted C G r.element x})
            old := positiveInsertionOldHom C G r.element
            inserted := positiveInsertionInserted C G r.element } := by
      unfold booleanInsertion
      split <;> simp_all
    rw [hz p hp, hz q hq]
    change ∃ e : positiveInsertionCarrier C G p.element ≃o
        positiveInsertionCarrier C G q.element,
      (∀ c, e (positiveInsertionOld C G p.element c) =
        positiveInsertionOld C G q.element c) ∧
      ∀ g, e (positiveInsertionInserted C G p.element g) =
        positiveInsertionInserted C G q.element g
    generalize p.element = a at h ⊢
    generalize q.element = b at h ⊢
    subst b
    exact ⟨OrderIso.refl _, (fun _ ↦ rfl), (fun _ ↦ rfl)⟩

end Paper
