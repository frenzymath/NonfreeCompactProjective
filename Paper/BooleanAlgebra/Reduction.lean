import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Zorn
import Paper.BooleanAlgebra.Regular

/-!
# Reductions for regular Boolean subalgebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 7.7 and Lemma 7.8,
p. 47. A reduction of a positive ambient element is a positive old element below which
every positive old element has positive meet with the ambient element.
-/

namespace Paper.BooleanAlgebra

/-- Every positive element of a Boolean algebra has a reduction to a regular subalgebra.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 7.8, p. 47, with the meaning
of reduction from Definition 7.7 on the same page. The homomorphism `L.subtype` is the
inclusion of `L` into `M`; order and positivity in `L` are inherited from `M`.

Proof: Consider the collection of sets `F` of positive elements of `L` that are pairwise
disjoint and whose images in `M` are disjoint from `b`. The empty set belongs to this
collection. The union of any inclusion-chain belongs to it too: positivity and disjointness
from `b` hold memberwise, and any two members of the union belong together to one member
of the chain, so are disjoint. Zorn's lemma therefore gives an inclusion-maximal such `F`.

The image of `F` is an antichain in `M`, since the inclusion preserves meets and bottom
and is injective. It is not maximal there: `b` is positive and is incompatible with every
member. If `F` were maximal in `L`, regularity would make its image maximal in `M`.
Thus `F` is not maximal in `L`. Since it is an antichain, failure of the compatibility
criterion for maximality gives a positive `a` in `L` disjoint from every member of `F`.

Let `d` be positive in `L` with `d ≤ a`. It too is disjoint from every member of `F`.
If its image had zero meet with `b`, adjoining `d` would still give a family in the
collection. Moreover `d` is not already in `F`: otherwise it would be disjoint from `a`
while lying below `a`, contradicting its positivity. This would strictly enlarge `F`,
contrary to its choice. Hence `(d : M) ⊓ b` is nonzero, equivalently positive. This is
exactly the required reduction property of `a`.
-/
theorem exists_reduction_of_regular {M : Type*} [BooleanAlgebra M]
    (L : BooleanSubalgebra M) (hL : IsRegularEmbedding L.subtype) (b : M) (hb : ⊥ < b) :
    ∃ a : L, ⊥ < a ∧ ∀ d : L, ⊥ < d → d ≤ a → ⊥ < (d : M) ⊓ b := by
  classical
  let P : Set (Set L) := {F | (∀ c ∈ F, c ≠ ⊥ ∧ (c : M) ⊓ b = ⊥) ∧
    F.PairwiseDisjoint id}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hs, has⟩
      exact (hc hs).1 a has
    · rintro a ⟨s, hs, has⟩ d ⟨t, ht, hdt⟩ had
      rcases eq_or_ne s t with rfl | hst
      · exact (hc hs).2 has hdt had
      · rcases hcc hs ht hst with hst | hts
        · exact (hc ht).2 (hst has) hdt had
        · exact (hc hs).2 has (hts hdt) had
  obtain ⟨F, hFmax⟩ := zorn_subset P hchain
  have hF := hFmax.prop
  have hFant : IsAntichain F := ⟨fun c hc ↦ (hF.1 c hc).1, hF.2⟩
  have hnotmax : ¬ ∀ a : L, a ≠ ⊥ → ∃ c ∈ F, a ⊓ c ≠ ⊥ := by
    intro h
    obtain ⟨c, ⟨d, hd, rfl⟩, hbc⟩ := (hL.2 F ⟨hFant, h⟩).2 b hb.ne'
    exact hbc (by simpa only [BooleanSubalgebra.subtype_apply, inf_comm]
      using (hF.1 d hd).2)
  push Not at hnotmax
  obtain ⟨a, ha, hadisj⟩ := hnotmax
  refine ⟨a, bot_lt_iff_ne_bot.mpr ha, ?_⟩
  intro d hd hda
  apply bot_lt_iff_ne_bot.mpr
  intro hdb
  have hdF : d ∉ F := by
    intro hdF
    exact hd.ne' (by simpa only [inf_eq_right.mpr hda] using hadisj d hdF)
  apply hdF
  apply hFmax.mem_of_prop_insert
  refine ⟨?_, hF.2.insert ?_⟩
  · intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact ⟨hd.ne', hdb⟩
    · exact hF.1 c hc
  · intro c hc _
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    calc
      d ⊓ c ≤ a ⊓ c := inf_le_inf_right c hda
      _ = ⊥ := hadisj c hc

end Paper.BooleanAlgebra
