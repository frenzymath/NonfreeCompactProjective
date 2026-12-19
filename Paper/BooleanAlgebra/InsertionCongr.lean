import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.CoproductCongr
import Paper.BooleanAlgebra.CompletionCongr

/-! # Transporting insertion along an isomorphism of old complete algebras

Source: Definition 7.1, formula (2), pp. 42--43, and Lemma 7.19,
pp. 55--56 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- An isomorphism of old complete algebras carrying the insertion point to
the insertion point extends across insertion, commuting with the old maps.
The auxiliary dense algebras, disjoint families, and generating sets may differ.

Source: Definition 7.1, formula (2), and the identifications in Lemma 7.19.

Proof: when the insertion point is zero, both constructions are idle and use
the given isomorphism. Otherwise restrict it to the insertion interval and its
complement. The insertion-interval isomorphism and the identity on the inserted
factor induce a coproduct isomorphism. Uniqueness of completion extends this
to the completed coproduct, commuting with its embedding. Take its product
with the complementary-interval isomorphism. The old map has coordinates
`a ∧ ¬u` and the completed old-factor image of `a ∧ u`; preservation of meets
and complements and the two commuting coproduct/completion squares give the
claimed old-map equation. -/
theorem booleanInsertion_congr {C D G : Type u}
    [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) (q : BooleanInsertionParameters D G)
    (e : C ≃o D) (hu : e p.element = q.element) :
    ∃ f : (booleanInsertion p).Carrier ≃o (booleanInsertion q).Carrier,
      ∀ a : C, f ((booleanInsertion p).old a) = (booleanInsertion q).old (e a) := by
  classical
  have he_bot : e ⊥ = ⊥ := e.map_bot
  have he_inf : ∀ a b, e (a ⊓ b) = e a ⊓ e b := e.map_inf
  have he_compl : ∀ a, e aᶜ = (e a)ᶜ := fun a ↦ map_compl' (e : BoundedLatticeHom C D) a
  by_cases hp : p.element = ⊥
  · have hq : q.element = ⊥ := by rw [← hu, hp, he_bot]
    have hz {A : Type u} [CompleteBooleanAlgebra A]
        (r : BooleanInsertionParameters A G) (hr : r.element = ⊥) :
        booleanInsertion r =
          { Carrier := A
            completeBooleanAlgebra := inferInstance
            dense := r.oldDense
            old := BoundedLatticeHom.id A
            inserted := fun _ ↦ ⊥ } := by
      unfold booleanInsertion
      exact dite_eq_left hr
    rw [hz p hp, hz q hq]
    exact ⟨e, fun _ ↦ rfl⟩
  · have hq : q.element ≠ ⊥ := by
      intro hz
      exact hp (e.injective (hu.trans (hz.trans he_bot.symm)))
    have hz {A : Type u} [CompleteBooleanAlgebra A]
        (r : BooleanInsertionParameters A G) (hr : r.element ≠ ⊥) :
        booleanInsertion r =
          { Carrier := positiveInsertionCarrier A G r.element
            completeBooleanAlgebra := inferInstance
            dense := BooleanSubalgebra.closure
              ((positiveInsertionOldHom A G r.element) '' (r.oldDense : Set A) ∪
                {z | ∃ (n : r.labels) (x : G), x ∈ r.generators ∧
                  z = positiveInsertionOldHom A G r.element (r.pieces n) ⊓
                    positiveInsertionInserted A G r.element x})
            old := positiveInsertionOldHom A G r.element
            inserted := positiveInsertionInserted A G r.element } := by
      unfold booleanInsertion
      exact dite_eq_right hr
    rw [hz p hp, hz q hq]
    change ∃ f : positiveInsertionCarrier C G p.element ≃o
        positiveInsertionCarrier D G q.element,
      ∀ a : C, f (positiveInsertionOld C G p.element a) =
        positiveInsertionOld D G q.element (e a)
    let intervalIso (a : C) (b : D) (hab : e a = b) :
        BooleanInterval a ≃o BooleanInterval b :=
      { toFun := fun x ↦ ⟨e x, hab ▸ e.monotone x.property⟩
        invFun := fun y ↦ ⟨e.symm y, by
          apply e.le_iff_le.mp
          have hy : (y : D) ≤ b := y.property
          simpa only [OrderIso.apply_symm_apply, hab] using hy⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y)
        map_rel_iff' := e.le_iff_le }
    let K := insertionCoproduct C G p.element
    let L := insertionCoproduct D G q.element
    let J := insertionCompletion C G p.element
    let M := insertionCompletion D G q.element
    let factors : ∀ i, insertionFactor C G p.element i ≃o
        insertionFactor D G q.element i := fun i ↦
      match i with
      | false => intervalIso p.element q.element hu
      | true => OrderIso.refl G
    obtain ⟨k, hk⟩ := booleanCoproduct_congr K L factors
    obtain ⟨j, hj⟩ := booleanCompletion_congr J M k
    have huc : e p.elementᶜ = q.elementᶜ := by rw [he_compl, hu]
    let left := intervalIso p.elementᶜ q.elementᶜ huc
    let f : positiveInsertionCarrier C G p.element ≃o
        positiveInsertionCarrier D G q.element :=
      { toEquiv := left.toEquiv.prodCongr j.toEquiv
        map_rel_iff' := by
          intro a b
          exact and_congr left.le_iff_le j.le_iff_le }
    refine ⟨f, ?_⟩
    intro a
    apply Prod.ext
    · apply Subtype.ext
      change e (a ⊓ p.elementᶜ) = e a ⊓ q.elementᶜ
      rw [he_inf, huc]
    · change j (J.embedding (K.inclusion false ⟨a ⊓ p.element, inf_le_right⟩)) =
        M.embedding (L.inclusion false ⟨e a ⊓ q.element, inf_le_right⟩)
      rw [hj, hk]
      congr 2
      apply Subtype.ext
      change e (a ⊓ p.element) = e a ⊓ q.element
      rw [he_inf, hu]

end Paper
