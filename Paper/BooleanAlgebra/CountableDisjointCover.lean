import Mathlib.Order.Zorn
import Paper.BooleanAlgebra.CCC

/-!
# A countable compatibility cover in a ccc Boolean algebra

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the maximal disjoint family
argument of Lemma 7.8, p. 47, and the ccc comparison in Lemma 7.10, p. 48.
-/

namespace Paper.BooleanAlgebra

/-- Every set of positive elements in a ccc Boolean algebra has a countable
pairwise disjoint subset meeting every element of the original set positively.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemmas 7.8 and 7.10,
pp. 47–48, the maximal-family and ccc arguments.

Proof: Apply Zorn to the pairwise disjoint subsets of the given positive set.
The union of an inclusion-chain remains pairwise disjoint, since two of its
members lie together in one set of the chain. A maximal such subset is countable
by ccc. If an element of the original set met none of its members positively,
it could be adjoined while keeping disjointness. Maximality would then put it
in the subset, where its disjointness from itself contradicts positivity.
-/
theorem exists_countable_disjoint_compatible_cover {B : Type*} [BooleanAlgebra B]
    (hB : IsCCC B) (s : Set B) (hpos : ∀ b ∈ s, b ≠ ⊥) :
    ∃ t : Set B, t ⊆ s ∧ t.Countable ∧ t.PairwiseDisjoint id ∧
      ∀ b ∈ s, ∃ a ∈ t, b ⊓ a ≠ ⊥ := by
  classical
  obtain ⟨t, ht⟩ := zorn_subset {t : Set B | t ⊆ s ∧ t.PairwiseDisjoint id} (by
    intro c hcp hc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun x hx ↦ Set.subset_sUnion_of_mem hx⟩
    · rintro b ⟨x, hx, hb⟩
      exact (hcp hx).1 hb
    · rintro b ⟨x, hx, hb⟩ d ⟨y, hy, hd⟩ hbd
      rcases hc.total hx hy with hxy | hyx
      · exact (hcp hy).2 (hxy hb) hd hbd
      · exact (hcp hx).2 hb (hyx hd) hbd)
  refine ⟨t, ht.1.1, hB t (fun b hb ↦ hpos b (ht.1.1 hb)) ht.1.2, ht.1.2, ?_⟩
  intro b hb
  by_contra! hnone
  have hins : (insert b t).PairwiseDisjoint id := by
    apply ht.1.2.insert
    intro a ha _
    exact disjoint_iff.mpr (hnone a ha)
  have hsub : insert b t ⊆ t := ht.2 ⟨Set.insert_subset hb ht.1.1, hins⟩
    (Set.subset_insert b t)
  have hbb := hnone b (hsub (Set.mem_insert b t))
  exact hpos b hb (by simpa using hbb)

end Paper.BooleanAlgebra
