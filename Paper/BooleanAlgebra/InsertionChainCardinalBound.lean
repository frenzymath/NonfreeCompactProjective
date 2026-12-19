import Paper.BooleanAlgebra.DenseCompletionSize
import Paper.BooleanAlgebra.InsertionDenseSize
import Paper.BooleanAlgebra.TestFamilyFactorSize
import Paper.BooleanAlgebra.InsertionChainIndexFacts

open scoped Cardinal

universe u

namespace Paper.InsertionChain

/-- All complete stages of an insertion chain have size at most `λ`.

Source: the size part of Lemma 8.6, p. 60 of
`literature/nonfree_tree_algebra_lecture.pdf`. Induct on stages. At zero use
the initial dense bound and countable dense joins. At a successor the old
carrier and the factor have size at most `λ`, so the insertion dense-size
bound applies; countable dense joins give the complete bound. At a nonzero
limit the dense stage is a surjective image of the disjoint union of earlier
dense stages. There are at most `λ` indices and each summand is a subset of
an earlier complete carrier of size at most `λ`. Thus the sum has size at
most `λ * λ = λ`. Apply the completion bound again. No nontriviality or
identification of the chosen old dense algebra with the designated one is needed.
-/
theorem stage_cardinal_mk_le {F : TestFamily.{u}} (K : InsertionChain F)
    (hA0 : Cardinal.mk K.initial.dense ≤ F.lam) :
    ∀ α : InsertionChainIndex F, Cardinal.mk (K.stage α).Carrier ≤ F.lam := by
  apply InsertionChainIndex.induction F
  · apply BooleanAlgebra.cardinal_mk_le_of_dense
      (K.stage_ccc _) (K.stage _).dense (K.stage_dense _) F.power_aleph0
    rw [K.stage_zero]
    exact hA0
  · intro γ ih
    apply BooleanAlgebra.cardinal_mk_le_of_dense
      (K.stage_ccc _) (K.stage _).dense (K.stage_dense _) F.power_aleph0
    rw [(K.successor γ).stage_eq]
    exact booleanInsertion_dense_cardinal_mk_le (K.successor γ).parameters
      F.uncountable.le F.power_aleph0 ih (F.cardinal_mk_G_le γ)
  · intro δ hδ ih
    apply BooleanAlgebra.cardinal_mk_le_of_dense
      (K.stage_ccc _) (K.stage _).dense (K.stage_dense _) F.power_aleph0
    let D := Σ α : Set.Iio δ, (K.stage α).dense
    let f : D → (K.stage δ).dense := fun p ↦
      ⟨K.embedding p.1.property.le p.2, K.embedding_dense (β := δ) p.1.property.le p.2 p.2.property⟩
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨α, hα, a, ha, heq⟩ := K.limit_union δ hδ x x.property
      refine ⟨⟨⟨α, hα⟩, ⟨a, ha⟩⟩, Subtype.ext heq⟩
    apply (Cardinal.mk_le_of_surjective hsurj).trans
    calc
      Cardinal.mk D = Cardinal.sum (fun α : Set.Iio δ ↦ Cardinal.mk (K.stage α).dense) :=
        Cardinal.mk_sigma _
      _ ≤ Cardinal.mk (Set.Iio δ) * ⨆ α : Set.Iio δ, Cardinal.mk (K.stage α).dense :=
        Cardinal.sum_le_mk_mul_iSup _
      _ ≤ F.lam * F.lam := mul_le_mul'
        ((Cardinal.mk_subtype_le _).trans (InsertionChainIndex.cardinal_mk_le F))
        (ciSup_le' fun (α : Set.Iio δ) ↦ (Cardinal.mk_subtype_le _).trans (ih α α.property))
      _ = F.lam := Cardinal.mul_eq_self F.uncountable.le

end Paper.InsertionChain
