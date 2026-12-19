import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.GeneratedTermRepresentation

/-!
# Finite expressions for the dense algebra of an insertion

Source: Definition 7.1, p. 43, and Definition 7.11, p. 49, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v

/-- Every dense insertion element is an expression in old dense elements and local generators.

Source: Definition 7.1, p. 43, and Definition 7.11, p. 49.
Proof: in a zero insertion the element itself is an old dense input. Otherwise the
insertion's dense algebra is the Boolean closure of the old dense image and local
piece/generator meets. The displayed family has exactly this range, and finite term
representation in a generated Boolean algebra supplies the expression. No positivity
hypothesis or nonempty generator family is needed.
-/
theorem booleanInsertion_dense_term {C G : Type u} [CompleteBooleanAlgebra C]
    [BooleanAlgebra G] (p : BooleanInsertionParameters C G) {N : Type v}
    (generator : N → G) (hg : Set.range generator = p.generators)
    (a : (booleanInsertion p).dense) :
    ∃ t : BooleanTerm (p.oldDense ⊕ (p.labels × N)),
      t.eval (Sum.elim (fun z ↦ (booleanInsertion p).old z.val)
        (fun z ↦ (booleanInsertion p).old (p.pieces z.1) ⊓
          (booleanInsertion p).inserted (generator z.2))) = a.val := by
  classical
  revert a
  unfold booleanInsertion
  by_cases hu : p.element = ⊥
  · rw [dite_eq_left hu]
    intro a
    exact ⟨.symbol (.inl a), rfl⟩
  · rw [dite_eq_right hu]
    intro a
    let old := positiveInsertionOldHom C G p.element
    let ins := positiveInsertionInserted C G p.element
    let gen : p.oldDense ⊕ (p.labels × N) → positiveInsertionCarrier C G p.element :=
      Sum.elim (fun z ↦ old z.val) (fun z ↦ old (p.pieces z.1) ⊓ ins (generator z.2))
    apply (mem_closure_range_iff_exists_booleanTerm gen a.val).mp
    have hr : Set.range gen = old '' (p.oldDense : Set C) ∪
        {z | ∃ (n : p.labels) (x : G), x ∈ p.generators ∧ z = old (p.pieces n) ⊓ ins x} := by
      ext z
      constructor
      · rintro ⟨x | ⟨n, x⟩, rfl⟩
        · exact Or.inl ⟨x.val, x.property, rfl⟩
        · exact Or.inr ⟨n, generator x, hg ▸ Set.mem_range_self x, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨n, x, hx, rfl⟩)
        · exact ⟨.inl ⟨x, hx⟩, rfl⟩
        · obtain ⟨q, rfl⟩ := hg.symm ▸ hx
          exact ⟨.inr (n, q), rfl⟩
    rw [hr]
    exact a.property

end Paper
