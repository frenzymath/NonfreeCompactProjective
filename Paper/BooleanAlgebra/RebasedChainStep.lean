import Paper.BooleanAlgebra.RebasedIntervalInsertionStep

/-! # Rebasing a recorded insertion chain step

Source: Lemma 7.19 and Proposition 7.21, pp. 55--57 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A recorded chain step can be rebased on an isomorphic relative old stage.
Source: Lemma 7.19 and Proposition 7.21, pp. 55--57.
Proof: replace the target stage by its literal insertion output using `stage_eq`; `old_eq`
then identifies the old map, and the rebased interval insertion theorem applies. -/
theorem InsertionChainStep.exists_rebased {F : TestFamily.{u}}
    {A B : InsertionStage.{u}} {γ : F.Index}
    {f : BoundedLatticeHom A.Carrier B.Carrier} (step : InsertionChainStep A B γ f)
    (c : A.Carrier) (S : InsertionStage.{u}) (E : S.Carrier ≃o BooleanInterval c)
    (hS : IsDenseSubalgebra S.dense) :
    ∃ (q : BooleanInsertionParameters S.Carrier (F.G γ))
      (e : (booleanInsertion q).Carrier ≃o BooleanInterval (f c)),
      q.oldDense = S.dense ∧ q.generators = step.parameters.generators ∧
        ∀ a : S.Carrier, (e ((booleanInsertion q).old a) : B.Carrier) = f (E a : A.Carrier) := by
  rcases step with ⟨p, heq, hf⟩
  subst B
  cases hf
  obtain ⟨q, e, hqD, hqG, _, he⟩ := exists_rebased_interval_insertion_step p c S E hS
  exact ⟨q, e, hqD, hqG, he⟩


end Paper
