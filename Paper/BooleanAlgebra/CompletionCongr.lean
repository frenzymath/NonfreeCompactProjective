import Paper.BooleanAlgebra.CompletionTheorem

universe u v w x

namespace Paper

/-- An isomorphism of Boolean algebras extends to their chosen completions.
Source: uniqueness in Proposition 6.5, pp. 36–37 of the supplied paper.
Precompose the second completion embedding with the given isomorphism. Its
range is unchanged and it is injective, so completion uniqueness applies. -/
theorem booleanCompletion_congr {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B]
    (C : BooleanCompletionData.{u, w} A) (D : BooleanCompletionData.{v, x} B)
    (e : A ≃o B) :
    ∃ f : C.Carrier ≃o D.Carrier,
      ∀ a : A, f (C.embedding a) = D.embedding (e a) := by
  let D' : BooleanCompletionData.{u, x} A :=
    { Carrier := D.Carrier
      completeBooleanAlgebra := D.completeBooleanAlgebra
      embedding := D.embedding.comp (e : BoundedLatticeHom A B)
      embedding_injective := D.embedding_injective.comp e.injective
      orderDense := by
        intro y hy
        obtain ⟨z, ⟨b, rfl⟩, hb, hby⟩ := D.orderDense y hy
        exact ⟨D.embedding b, ⟨e.symm b, by simp⟩, hb, hby⟩ }
  obtain ⟨f, hf, _⟩ := (booleanCompletion_exists_unique A).2 C D'
  exact ⟨f, hf⟩

end Paper
