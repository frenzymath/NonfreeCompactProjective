import Paper.BooleanAlgebra.CCC

/-!
# The countable chain condition under embeddings

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.3, ccc paragraph,
p. 45. The source uses that relative intervals inherit ccc. The same antichain-image
argument applies to any injective map preserving bottom and binary meets; preservation
of the unit is deliberately unnecessary for inclusions of relative intervals.
-/

universe u v

namespace Paper.BooleanAlgebra

/-- An injective map preserving bottom and meets pulls ccc back to its domain.

Source: the relative-interval ccc argument in Proposition 7.3, p. 45 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Let `s` be a positive pairwise disjoint subset of the domain. Injectivity and
preservation of bottom make every element of `f '' s` positive. Meet and bottom
preservation make this image pairwise disjoint. The target's ccc makes the image
countable, and injectivity then makes `s` countable. No preservation of top is needed.
-/
theorem isCCC_of_injective_inf_bot {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (f : A → B) (hf : Function.Injective f)
    (hbot : f ⊥ = ⊥) (hinf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (hB : IsCCC B) : IsCCC A := by
  intro s hs hpair
  apply Set.countable_of_injective_of_countable_image hf.injOn
  apply hB
  · rintro _ ⟨a, ha, rfl⟩ hz
    exact hs a ha (hf (hz.trans hbot.symm))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    change Disjoint (f a) (f b)
    rw [disjoint_iff]
    have hab' : a ⊓ b = ⊥ :=
      disjoint_iff.mp (hpair.disjoint_of_ne ha hb (ne_of_apply_ne f hab))
    rw [← hinf, hab', hbot]

end Paper.BooleanAlgebra
