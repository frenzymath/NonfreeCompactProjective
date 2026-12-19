import Paper.BooleanAlgebra.Regular

/-!
# Regularity of the maps into a directed union

Source: the regularity argument in Lemma 7.10, printed p. 48 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v w

namespace Paper.BooleanAlgebra

/-- If a compatible injective cone is covered by its stage images, regular transition
maps make every cone map regular.

Source: the regularity paragraph in Lemma 7.10, p. 48 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: finite Boolean operations and injectivity carry an antichain to an antichain.
For maximality, represent a positive element of the vertex in one stage and pass to a
common upper stage with the stage of the proposed maximal antichain. The transition
image of that antichain is maximal there by regularity. Some member meets the positive
representative. Injectivity of the upper cone map preserves that nonzero meet, and
compatibility identifies it with the required meet in the vertex. Continuity and ccc
are not needed for regularity; they are used separately to prove ccc of the union. -/
theorem regularEmbedding_of_directed_cone {ι : Type u} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] (A : ι → Type v) [∀ i, BooleanAlgebra (A i)]
    {B : Type w} [BooleanAlgebra B]
    (f : ∀ i k, i ≤ k → BoundedLatticeHom (A i) (A k))
    (hf : ∀ i k h, IsRegularEmbedding (f i k h))
    (j : ∀ i, BoundedLatticeHom (A i) B)
    (hinj : ∀ i, Function.Injective (j i))
    (hj : ∀ i k h, (j k).comp (f i k h) = j i)
    (hcover : ∀ b : B, ∃ i a, j i a = b) (i : ι) : IsRegularEmbedding (j i) := by
  refine ⟨hinj i, ?_⟩
  intro M hM
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ hzero
    exact hM.1.1 a ha (hinj i (hzero.trans (map_bot (j i)).symm))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    apply disjoint_iff.mpr
    change j i a ⊓ j i b = ⊥
    have hdis : a ⊓ b = ⊥ :=
      disjoint_iff.mp (hM.1.2 ha hb (fun h ↦ hab (congrArg (j i) h)))
    rw [← map_inf, hdis, map_bot]
  · intro b hb
    obtain ⟨k, x, rfl⟩ := hcover b
    obtain ⟨l, hil, hkl⟩ := exists_ge_ge i k
    have hx : f k l hkl x ≠ ⊥ := by
      intro hzero
      have hx0 := (hf k l hkl).1 (hzero.trans (map_bot (f k l hkl)).symm)
      exact hb (hx0 ▸ map_bot (j k))
    obtain ⟨_, ⟨a, ha, rfl⟩, hmeet⟩ :=
      ((hf i l hil).2 M hM).2 (f k l hkl x) hx
    refine ⟨j i a, ⟨a, ha, rfl⟩, ?_⟩
    intro hzero
    apply hmeet
    apply hinj l
    calc
      j l (f k l hkl x ⊓ f i l hil a) =
          j l (f k l hkl x) ⊓ j l (f i l hil a) := map_inf (j l) _ _
      _ = j k x ⊓ j i a := congrArg₂ (· ⊓ ·)
        (DFunLike.congr_fun (hj k l hkl) x) (DFunLike.congr_fun (hj i l hil) a)
      _ = ⊥ := hzero
      _ = j l ⊥ := (map_bot (j l)).symm

end Paper.BooleanAlgebra
