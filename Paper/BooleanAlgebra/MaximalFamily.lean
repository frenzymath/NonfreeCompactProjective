import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Zorn
import Paper.BooleanAlgebra.DenseSubalgebra

/-!
# Maximal disjoint positive families below an element

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.10, maximal-family construction on p. 39.
-/

namespace Paper.BooleanAlgebra

/-- A dense Boolean subalgebra has an inclusion-maximal family of positive, pairwise disjoint elements
below any prescribed ambient element.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.10, maximal-family construction on p. 39.

Proof: Let `P` be the collection of subsets `M` of `A` such that every member of `M` is positive and
below `x`, and distinct members of `M` are disjoint in `C`. The empty set belongs to `P`. If `K` is an
inclusion-chain in `P`, its union is again in `P`: positivity and the bound by `x` are memberwise,
while any two members of the union lie together in one member of the chain and are therefore disjoint.
Thus every chain has an upper bound in `P`, including the empty chain. The subset form of Zorn's lemma
now gives an `M` maximal under inclusion among the members of `P`, which is the required family.
Density is part of the surrounding Lemma 6.10 hypothesis, although it is not needed for this Zorn
existence step.
-/
theorem exists_maximal_disjoint_family {C : Type*} [BooleanAlgebra C]
    (A : BooleanSubalgebra C) (hA : Paper.IsDenseSubalgebra A) (x : C) :
    ∃ M : Set C,
      Maximal (fun M : Set C ↦
        M ⊆ (A : Set C) ∧
          (∀ a ∈ M, ⊥ < a ∧ a ≤ x) ∧
          M.PairwiseDisjoint id) M := by
  apply zorn_subset {M : Set C | M ⊆ (A : Set C) ∧
    (∀ a ∈ M, ⊥ < a ∧ a ≤ x) ∧ M.PairwiseDisjoint id}
  intro c hcp hc
  refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨s, hs, ha⟩
    exact (hcp hs).1 ha
  · rintro a ⟨s, hs, ha⟩
    exact (hcp hs).2.1 a ha
  · rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩ hab
    rcases hc.total hs ht with hst | hts
    · exact (hcp ht).2.2 (hst ha) hb hab
    · exact (hcp hs).2.2 ha (hts hb) hab

end Paper.BooleanAlgebra
