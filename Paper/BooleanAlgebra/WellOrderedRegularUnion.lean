import Paper.BooleanAlgebra.ContinuousRegularUnion
import Paper.BooleanAlgebra.RegularEmbeddingTransport

/-!
# Continuous regular unions indexed by any well-ordered type

Source: Lemma 7.10, p. 48 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper.BooleanAlgebra

/-- A continuous well-ordered union of ccc subalgebras regular in the union is ccc.

Source: Lemma 7.10, p. 48 of `literature/nonfree_tree_algebra_lecture.pdf`.
Identify the index order with the ordinals below its order type. Regularity in the
ambient union implies regularity of every intermediate inclusion by cancellation
through the injective later inclusion. The order isomorphism carries nonzero limit
indices to nonzero limit indices, so continuity and coverage pass to the ordinal
indexing. Apply the continuous regular union theorem. A nonempty index gives a
positive order type; a last index and trivial subalgebras are allowed. -/
theorem isCCC_of_wellOrdered_regular_union {B : Type u} [BooleanAlgebra B]
    {I : Type v} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (A : I → BooleanSubalgebra B) (hmono : Monotone A)
    (hccc : ∀ i, IsCCC (A i))
    (hregular : ∀ i, IsRegularEmbedding (A i).subtype)
    (hcontinuous : ∀ i : I, Order.IsSuccLimit i →
      ∀ b ∈ A i, ∃ k : I, k < i ∧ b ∈ A k)
    (hcover : ∀ b : B, ∃ i, b ∈ A i) : IsCCC B := by
  classical
  let δ := Ordinal.type (α := I) (· < ·)
  let e : Set.Iio δ ≃o I :=
    { toEquiv := (Ordinal.enum (α := I) (· < ·)).toEquiv
      map_rel_iff' := by
        intro a b
        change Ordinal.enum (α := I) (· < ·) a ≤ Ordinal.enum (α := I) (· < ·) b ↔ a ≤ b
        simp only [← not_lt, Ordinal.enum_lt_enum] }
  have hδ : 0 < δ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (show 0 ≤ Ordinal.typein (α := I) (· < ·) i from bot_le).trans_lt
      (Ordinal.typein_lt_type (· < ·) i)
  apply (isCCC_and_regular_of_continuous_chain hδ (fun i ↦ A (e i))
    (hmono.comp e.monotone) (fun i ↦ hccc (e i)) ?_ ?_ ?_).1
  · intro i k h
    apply regularEmbedding_of_injective_comp
      (BooleanSubalgebra.inclusion (hmono (e.monotone h))) (A (e k)).subtype
      (A (e k)).subtype_injective
    exact hregular (e i)
  · intro i hi b hb
    have hi' : Order.IsSuccLimit (e i) := by
      apply (Ordinal.typein (α := I) (· < ·)).isSuccLimit_apply_iff.mp
      change Order.IsSuccLimit (Ordinal.typein (α := I) (· < ·)
        (Ordinal.enum (α := I) (· < ·) i))
      exact (congrArg Order.IsSuccLimit
        (Ordinal.typein_enum (α := I) (· < ·) i.property)).mpr hi
    obtain ⟨k, hki, hbk⟩ := hcontinuous (e i) hi' b hb
    exact ⟨e.symm k, by simpa only [e.symm_apply_apply] using e.symm.strictMono hki,
      by simpa only [e.apply_symm_apply] using hbk⟩
  · intro b
    obtain ⟨i, hi⟩ := hcover b
    exact ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi⟩

end Paper.BooleanAlgebra
