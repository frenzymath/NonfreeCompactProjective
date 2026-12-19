import Paper.Tree.RestrictAtTriple
import Paper.Tree.PrefixAtTriple
import Paper.Tree.PrefixEntryExt

/-!
# Equal raw prefixes through an actual triple give equal restrictions there

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Equal raw prefixes through an actual triple give equal restrictions there.
Source: Definition 3.3, p. 11, and the excluded-prefix check in Lemma 4.14, p. 29.

Proof: entrywise prefix equality identifies the triple at that position and the
entire preceding raw prefix. Both preceding prefixes consist of tagged triples;
injectivity of tagging identifies the triple lists. The explicit restriction
formula then gives the same terminal node and selected scalar. -/
theorem RawNode.restrict_eq_of_rawPrefix_eq {L : Set (Ordinal.{u})} (v w : RawNode L)
    (i j : ℕ) (hij : i < j) (hv : ∃ t : Triple L, v.entry i = some (Sum.inl t))
    (he : v.rawPrefix j = w.rawPrefix j) (m : Fin 3) : v.restrict i m = w.restrict i m := by
  obtain ⟨t, ht⟩ := hv
  have he' := (RawNode.rawPrefix_eq_iff v w j).mp he
  have ht' : w.entry i = some (Sum.inl t) := (he' i hij).symm.trans ht
  have hpre : v.rawPrefix i = w.rawPrefix i :=
    (RawNode.rawPrefix_eq_iff v w i).mpr (fun n hn ↦ he' n (hn.trans hij))
  rw [v.rawPrefix_of_entry_triple i t ht, w.rawPrefix_of_entry_triple i t ht'] at hpre
  have hp : v.triplePrefix i = w.triplePrefix i :=
    (List.map_injective_iff.mpr (by
      intro x y hh
      exact Sum.inl.inj (Option.some.inj hh))) hpre
  rw [v.restrict_of_entry_triple i t ht, w.restrict_of_entry_triple i t ht', hp]

end Paper
