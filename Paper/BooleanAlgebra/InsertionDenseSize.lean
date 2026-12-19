import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.GeneratedSubalgebraSize

open scoped Cardinal

universe u

namespace Paper

/-- The dense algebra of one insertion is small when both input carriers are small.

Source: Definition 7.1, pp. 42--43, and proof of Lemma 8.6, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`. In the idle branch the dense
algebra is a subset of `C`. Otherwise its generators are the old dense image
and the image of `labels × generators` under the local-meet function. These
sets have sizes at most `κ`, since the labels are countable, both input
carriers have size at most `κ`, and `κ * κ = κ`. The union has size at most
`κ + κ = κ`; apply the finite-expression bound to its Boolean closure.
-/
theorem booleanInsertion_dense_cardinal_mk_le {C G : Type u}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hpow : κ ^ ℵ₀ = κ)
    (hC : Cardinal.mk C ≤ κ) (hG : Cardinal.mk G ≤ κ) :
    Cardinal.mk (booleanInsertion p).dense ≤ κ := by
  classical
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
    exact (Cardinal.mk_subtype_le _).trans hC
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
    dsimp only [I1]
    apply cardinal_mk_booleanSubalgebra_closure_le _ hκ hpow
    apply (Cardinal.mk_union_le _ _).trans
    apply Cardinal.add_le_of_le hκ
    · exact Cardinal.mk_image_le.trans ((Cardinal.mk_subtype_le _).trans hC)
    · let f : p.labels × p.generators → positiveInsertionCarrier C G p.element :=
        fun q ↦ positiveInsertionOldHom C G p.element (p.pieces q.1) ⊓
          positiveInsertionInserted C G p.element q.2
      have heq : {z | ∃ (n : p.labels) (x : G), x ∈ p.generators ∧
          z = positiveInsertionOldHom C G p.element (p.pieces n) ⊓
            positiveInsertionInserted C G p.element x} = Set.range f := by
        ext z
        constructor
        · rintro ⟨n, x, hx, rfl⟩
          exact ⟨(n, ⟨x, hx⟩), rfl⟩
        · rintro ⟨⟨n, x⟩, rfl⟩
          exact ⟨n, x, x.property, rfl⟩
      rw [heq]
      have hlabels : Cardinal.lift.{u} (Cardinal.mk p.labels) ≤ ℵ₀ := by
        simp
      apply Cardinal.mk_range_le.trans
      calc
        Cardinal.mk (p.labels × p.generators) =
            Cardinal.lift.{u} (Cardinal.mk p.labels) * Cardinal.mk p.generators := by simp
        _ ≤ κ * κ := mul_le_mul'
          (hlabels.trans hκ)
          ((Cardinal.mk_subtype_le _).trans hG)
        _ = κ := Cardinal.mul_eq_self hκ

end Paper
