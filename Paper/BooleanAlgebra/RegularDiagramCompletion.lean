import Paper.BooleanAlgebra.CompletionTheorem
import Paper.BooleanAlgebra.CompletionExtension

/-!
# Completing a regular cone compatibly

Source: the limit-stage construction following Lemma 7.10, printed p. 49 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v w

namespace Paper.BooleanAlgebra

/-- Complete a regular Boolean cone, extending each stage map and retaining every
compatibility equation between the given stage completions.

Source: Lemma 6.12 and the construction following Lemma 7.10, pp. 39--40 and 49 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: choose a completion of the cone's vertex. The regular completion-extension theorem
gives, for every stage, its unique complete embedding into that completion. For two stages,
the new map after the given transition is a complete embedding: injectivity composes and
preservation of arbitrary joins composes by the image-of-image identity. It commutes with
the dense-stage embeddings by the two extension equations and the cone equation. Uniqueness
of the direct extension therefore identifies it with that composite. The index need not be
directed, and no cardinal or ccc hypotheses are required for this step. -/
theorem exists_completion_of_regular_cone {ι : Type u} [Preorder ι]
    (A : ι → Type v) [∀ i, BooleanAlgebra (A i)]
    {B : Type v} [BooleanAlgebra B]
    (f : ∀ i k, i ≤ k → BoundedLatticeHom (A i) (A k))
    (j : ∀ i, BoundedLatticeHom (A i) B)
    (hj : ∀ i k h, (j k).comp (f i k h) = j i)
    (hregular : ∀ i, IsRegularEmbedding (j i))
    (CA : ∀ i, BooleanCompletionData.{v, w} (A i))
    (e : ∀ i k, i ≤ k → BoundedLatticeHom (CA i).Carrier (CA k).Carrier)
    (he : ∀ i k h, IsCompletionExtension (f i k h) (CA i) (CA k) (e i k h)) :
    ∃ (CB : BooleanCompletionData.{v, v} B)
      (E : ∀ i, BoundedLatticeHom (CA i).Carrier CB.Carrier),
      (∀ i, IsCompletionExtension (j i) (CA i) CB (E i)) ∧
      ∀ i k h, (E k).comp (e i k h) = E i := by
  classical
  obtain ⟨CB⟩ := (Paper.booleanCompletion_exists_unique.{v, v, v} B).1
  have hex (i : ι) := (regularEmbedding_completionExtension.{v, v, v, w, v, w, w, v}
    (j i) (hregular i)).1
    (CA i) CB
  choose E hE hunique using hex
  refine ⟨CB, E, hE, ?_⟩
  intro i k h
  apply hunique i
  refine ⟨⟨(hE k).1.1.comp (he i k h).1.1, ?_⟩, ?_⟩
  · intro s
    change E k (e i k h (sSup s)) = sSup ((E k).comp (e i k h) '' s)
    rw [(he i k h).1.2, (hE k).1.2, Set.image_image]
    rfl
  · intro a
    change E k (e i k h ((CA i).embedding a)) = CB.embedding (j i a)
    rw [(he i k h).2, (hE k).2]
    exact congrArg CB.embedding (DFunLike.congr_fun (hj i k h) a)

end Paper.BooleanAlgebra
