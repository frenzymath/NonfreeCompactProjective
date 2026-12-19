import Paper.Tree.RestrictAtTriple

/-!
# Equal restrictions in all three choices recover the actual triple at their

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Equal restrictions in all three choices recover the actual triple at their
common level. Source: Definition 3.3, p. 11, and Lemma 4.14, p. 30.

Proof: each restriction is a terminal ending in the selected triple scalar.
Equality gives equality of all three final scalars; extensionality identifies
the order embeddings representing the triples. -/
theorem RawNode.entry_eq_of_restrict_eq {L : Set (Ordinal.{u})} (v w : RawNode L)
    (i : ℕ) (hv : ∃ t : Triple L, v.entry i = some (Sum.inl t))
    (hw : ∃ t : Triple L, w.entry i = some (Sum.inl t))
    (he : ∀ m : Fin 3, v.restrict i m = w.restrict i m) : v.entry i = w.entry i := by
  obtain ⟨t, ht⟩ := hv
  obtain ⟨t', ht'⟩ := hw
  have htt : t = t' := by
    apply RelEmbedding.ext
    intro m
    have hh := he m
    rw [v.restrict_of_entry_triple i t ht, w.restrict_of_entry_triple i t' ht'] at hh
    exact (RawNode.terminal.inj hh).2
  rw [ht, ht', htt]

end Paper
