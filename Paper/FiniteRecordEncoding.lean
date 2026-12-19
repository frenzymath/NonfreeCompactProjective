import Mathlib.Logic.Encodable.Basic

/-!
# Absorbing countable metadata into finite lists

Source: the count of finite records in Lemma 4.14, page 30 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper
universe u v

/-- A countable metadata item and a list can be encoded in a list over any alphabet
containing an injective copy of the natural numbers. Source: the record-counting
argument of Lemma 4.14, page 30 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: encode the metadata injectively by a natural number, apply the given embedding,
and prepend the resulting letter to the original list. Equality of cons lists recovers
both the natural number and the tail, and injectivity recovers the metadata. -/
theorem finiteRecord_list_embedding (A : Type u) [Encodable A] {K : Type v}
    (e : ℕ ↪ K) : Nonempty ((A × List K) ↪ List K) := by
  refine ⟨⟨fun p ↦ e (Encodable.encode p.1) :: p.2, ?_⟩⟩
  intro p q h
  obtain ⟨hh, ht⟩ := List.cons.inj h
  exact Prod.ext (Encodable.encode_injective (e.injective hh)) ht

end Paper
