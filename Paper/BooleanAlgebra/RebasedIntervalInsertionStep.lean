import Paper.BooleanAlgebra.IntervalInsertionStep
import Paper.BooleanAlgebra.InsertionCongr
import Paper.BooleanAlgebra.InsertionChain

/-! # The successor step on a reconstructed relative carrier

Source: the successor construction of Proposition 7.21, pp. 56--57 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The relative successor can be constructed literally on any isomorphic old
stage, preserving its own dense algebra and the prescribed factor generators.

Source: Lemma 7.19 and Proposition 7.21, pp. 55--57.

Proof: map the old stage's dense algebra to the actual old interval by the
comparison isomorphism. Isomorphisms preserve positivity and order, so the image
is dense. Choose relative insertion parameters there by
`exists_interval_insertion_step`. In the reconstructed carrier, ccc follows
by its injective bottom/meet-preserving map into the original carrier. Choose
parameters there at the inverse image of the relative insertion point, using
its own dense algebra and the prescribed generators. The two parameter points
correspond. The theorem `booleanInsertion_congr` identifies their complete
outputs and old maps. Compose with the actual-interval isomorphism from the
relative successor theorem. This includes zero bounds and zero relative points. -/
theorem exists_rebased_interval_insertion_step {C G : Type u}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) (c : C)
    (S : InsertionStage.{u}) (E : S.Carrier ≃o BooleanInterval c)
    (hS : IsDenseSubalgebra S.dense) :
    ∃ (q : BooleanInsertionParameters S.Carrier G)
      (e : (booleanInsertion q).Carrier ≃o BooleanInterval ((booleanInsertion p).old c)),
      q.oldDense = S.dense ∧ q.generators = p.generators ∧
        q.element = E.symm (⟨c ⊓ p.element, inf_le_left⟩ : BooleanInterval c) ∧
        ∀ a : S.Carrier,
          (e ((booleanInsertion q).old a) : (booleanInsertion p).Carrier) =
            (booleanInsertion p).old (E a : C) := by
  classical
  have : Nontrivial G := p.nontrivial
  let D : BooleanSubalgebra (BooleanInterval c) :=
    S.dense.map (E : BoundedLatticeHom S.Carrier (BooleanInterval c))
  have hD : IsDenseSubalgebra D := by
    intro x hx
    have hx' : ⊥ < E.symm x := by
      simpa only [E.symm.map_bot] using E.symm.strictMono hx
    obtain ⟨a, ha, hapos, hax⟩ := hS (E.symm x) hx'
    refine ⟨E a, ⟨a, ha, rfl⟩, ?_, ?_⟩
    · simpa only [E.map_bot] using E.strictMono hapos
    · simpa only [E.apply_symm_apply] using E.monotone hax
  obtain ⟨r, er, _, hrG, hrv, her⟩ := exists_interval_insertion_step p c D hD
  have hccc : BooleanAlgebra.IsCCC S.Carrier :=
    BooleanAlgebra.isCCC_of_injective_inf_bot
      (fun a : S.Carrier ↦ (E a : C)) (Subtype.val_injective.comp E.injective)
      (congrArg Subtype.val E.map_bot)
      (fun a b ↦ congrArg Subtype.val (E.map_inf a b)) p.ccc
  obtain ⟨q, hqD, hqG, hqv⟩ := exists_insertionParameters S.dense hS hccc
    p.knaster p.generators p.generators_generate
    (E.symm (⟨c ⊓ p.element, inf_le_left⟩ : BooleanInterval c))
  have hqr : E q.element = r.element := by rw [hqv, E.apply_symm_apply, hrv]
  obtain ⟨e, he⟩ := booleanInsertion_congr q r E hqr
  refine ⟨q, e.trans er, hqD, hqG, hqv, ?_⟩
  intro a
  change (er (e ((booleanInsertion q).old a)) : (booleanInsertion p).Carrier) = _
  rw [he]
  exact her (E a)

end Paper
