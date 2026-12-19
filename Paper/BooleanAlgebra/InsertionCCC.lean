import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.ChainConditions
import Paper.BooleanAlgebra.CCCEmbedding
import Paper.BooleanAlgebra.DenseEmbeddingCCC

/-!
# The countable chain condition after one insertion

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.3,
pp. 44--45, specifically the ccc argument on p. 45.

The hypotheses of Definition 7.1, including ccc of the old complete algebra
and the nontrivial Knaster property of the inserted algebra, are bundled in
`BooleanInsertionParameters`. This module states the nonzero insertion case.
-/

universe u

namespace Paper

/-- A nonzero insertion in Definition 7.1 preserves the countable chain condition.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.3,
pp. 44--45, the ccc paragraph on p. 45.

Proof: Write `v = p.element`. Each old relative interval `C ↾ v` and `C ↾ ¬v`
is ccc: the inclusion into `C` preserves bottom and meets and is injective, so
it takes any set of positive pairwise disjoint interval elements to such a set
in `C`. That image is countable by `p.ccc`, hence the original set is countable.
The first interval `C ↾ v` is nontrivial since `v ≠ ⊥`; `G` is nontrivial and
Knaster by `p.nontrivial` and `p.knaster`. Lemma 7.2(2) therefore makes their
coproduct `K` ccc. The chosen completion of `K` has a dense embedded copy of
`K`, which is ccc because the embedding is a Boolean isomorphism onto its image.
Lemma 7.2(4) then makes the completion ccc. By Lemma 7.2(3), its direct product
with the ccc interval `C ↾ ¬v` is ccc. Unfolding the nonzero branch of
`booleanInsertion` identifies this product with `(booleanInsertion p).Carrier`.
The argument allows `v = ⊤`, when the complementary interval is trivial.
-/
theorem booleanInsertion_isCCC {C G : Type u} [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) (hu : p.element ≠ ⊥) :
    Paper.BooleanAlgebra.IsCCC (booleanInsertion p).Carrier := by
  classical
  have hinterval (v : C) : BooleanAlgebra.IsCCC (BooleanInterval v) :=
    BooleanAlgebra.isCCC_of_injective_inf_bot
      (fun x : BooleanInterval v ↦ (x : C)) Subtype.coe_injective rfl
      (fun _ _ ↦ rfl) p.ccc
  let : Nontrivial G := p.nontrivial
  let : Nontrivial (BooleanInterval p.element) :=
    nontrivial_of_ne (⊥ : BooleanInterval p.element) ⊤ (by
      intro h
      exact hu (congrArg (fun x : BooleanInterval p.element ↦ (x : C)) h).symm)
  let : ∀ i, Nontrivial (insertionFactor C G p.element i) := by
    intro i
    cases i <;> infer_instance
  have hK : BooleanAlgebra.IsCCC (insertionCoproduct C G p.element).Carrier :=
    isCCC_of_ccc_knaster_coproduct
      (insertionCoproduct C G p.element).inclusion
      (insertionCoproduct C G p.element).isCoproduct
      (hinterval p.element) p.knaster
  have hcompletion : BooleanAlgebra.IsCCC (insertionCompletion C G p.element).Carrier :=
    BooleanAlgebra.isCCC_of_dense_embedding
      (insertionCompletion C G p.element).embedding
      (insertionCompletion C G p.element).embedding_injective
      (insertionCompletion C G p.element).orderDense hK
  have hprod := isCCC_prod (hinterval p.elementᶜ) hcompletion
  let I1 : BooleanInsertion C G :=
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
    simp [booleanInsertion, hu, I1]
  rw [hI]
  exact hprod

end Paper
