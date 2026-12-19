import Paper.BooleanAlgebra.Regular

/-!
# Transporting regular Boolean embeddings

Source: Definition 2.18, p. 9, and the identification of stages with their images in
Lemma 7.10, p. 48 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v w

namespace Paper.BooleanAlgebra

/-- Regular embeddings compose.

Source: Definition 2.18, p. 9 of `literature/nonfree_tree_algebra_lecture.pdf`.
Injectivity composes. A maximal antichain first maps to a maximal antichain under the
first map and then under the second; the two images equal the image of the composite. -/
theorem IsRegularEmbedding.comp {A : Type u} {B : Type v} {C : Type w}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    {f : BoundedLatticeHom A B} {g : BoundedLatticeHom B C}
    (hg : IsRegularEmbedding g) (hf : IsRegularEmbedding f) :
    IsRegularEmbedding (g.comp f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro M hM
  simpa only [Set.image_image, BoundedLatticeHom.coe_comp, Function.comp_def] using
    hg.2 _ (hf.2 M hM)

/-- A bijective Boolean homomorphism is regular.

Source: Definition 2.18, p. 9, as used when identifying stages with their images in
Lemma 7.10, p. 48 of `literature/nonfree_tree_algebra_lecture.pdf`.
Injectivity preserves positivity and disjointness. Represent any positive target element
in the domain using surjectivity. Maximality in the domain supplies a member with nonzero
meet; injectivity preserves that nonzero meet in the target. -/
theorem regularEmbedding_of_bijective {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (f : BoundedLatticeHom A B)
    (hf : Function.Bijective f) : IsRegularEmbedding f := by
  refine ⟨hf.1, ?_⟩
  intro M hM
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ hz
    exact hM.1.1 a ha (hf.1 (hz.trans (map_bot f).symm))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    apply disjoint_iff.mpr
    change f a ⊓ f b = ⊥
    have hdis : a ⊓ b = ⊥ := disjoint_iff.mp (hM.1.2 ha hb (ne_of_apply_ne f hab))
    rw [← map_inf, hdis, map_bot]
  · intro b hb
    obtain ⟨a, rfl⟩ := hf.2 b
    have ha : a ≠ ⊥ := fun hz ↦ hb (hz ▸ map_bot f)
    obtain ⟨c, hc, hac⟩ := hM.2 a ha
    refine ⟨f c, ⟨c, hc, rfl⟩, ?_⟩
    intro hz
    apply hac
    apply hf.1
    simpa only [map_inf, map_bot] using hz

/-- Regularity of a composite reflects through an injective second map.

Source: Definition 2.18, p. 9, and the regular-inclusion argument in Lemma 7.10,
p. 48 of `literature/nonfree_tree_algebra_lecture.pdf`.
The composite's injectivity gives injectivity of the first map. Finite Boolean operations
preserve the antichain property. Given a positive element in the middle algebra, its
image is positive by injectivity of the second map. Maximality of the composite image
provides a nonzero meet upstairs. A zero meet in the middle algebra would map to zero,
so the same antichain member witnesses maximality there. -/
theorem regularEmbedding_of_injective_comp {A : Type u} {B : Type v} {C : Type w}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    (f : BoundedLatticeHom A B) (g : BoundedLatticeHom B C)
    (hg : Function.Injective g) (hgf : IsRegularEmbedding (g.comp f)) :
    IsRegularEmbedding f := by
  have hf : Function.Injective f := fun _ _ h ↦ hgf.1 (congrArg g h)
  refine ⟨hf, ?_⟩
  intro M hM
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ hz
    exact hM.1.1 a ha (hf (hz.trans (map_bot f).symm))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    apply disjoint_iff.mpr
    change f a ⊓ f b = ⊥
    have hdis : a ⊓ b = ⊥ := disjoint_iff.mp (hM.1.2 ha hb (ne_of_apply_ne f hab))
    rw [← map_inf, hdis, map_bot]
  · intro b hb
    have hgb : g b ≠ ⊥ := fun hz ↦ hb (hg (hz.trans (map_bot g).symm))
    obtain ⟨_, ⟨a, ha, rfl⟩, hmeet⟩ := (hgf.2 M hM).2 (g b) hgb
    refine ⟨f a, ⟨a, ha, rfl⟩, ?_⟩
    intro hz
    apply hmeet
    change g b ⊓ g (f a) = ⊥
    rw [← map_inf, hz, map_bot]

end Paper.BooleanAlgebra
