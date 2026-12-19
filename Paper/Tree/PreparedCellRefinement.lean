import Paper.Tree.PreparedCells
import Paper.BooleanAlgebra.GeneratingCells
import Paper.Tree.PreparationCutoff
import Paper.Tree.BranchRestrictionData

/-!
# Nonzero prepared cells below positive elements

Source: Lemma 6.17 and the preparation paragraph after Definition 6.15,
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 41–42.
-/

namespace Paper

universe u

/-- Every positive tree-algebra element has a positive prepared cell below it.

Source: the opening and preparation steps in the proof of Lemma 6.17, with the
paragraph following Definition 6.15, pp. 41–42 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Choose a two-valued homomorphism sending the positive element to true,
and a finite signed cylinder below the element whose signs agree with that
homomorphism. Finite generation and the Boolean truth tables supply this
cylinder. Choose a positive cutoff bounding all its finite support lengths and
separating every pair of its support branches. Adjoin all three restrictions
below this cutoff of all these branches, and sign the enlarged finite support
by the same homomorphism. All added nodes are finite of length at most the
cutoff, so there are no new branches and prefix separation is preserved. The
enlarged support satisfies the restriction requirement. Every factor of its
signed cell maps to true, so the cell is nonzero. It lies below the old cylinder
because all old factors are retained, hence below the given element. This is
the paper's satisfying-assignment refinement with an explicit assignment. -/
theorem Tree.exists_prepared_cell_le {L : Set (Ordinal.{u})} (I : Tree L)
    (b : I.Algebra) (hb : b ≠ ⊥) :
    ∃ (P N : Finset I.Node) (k : ℕ),
      I.IsPrepared P N k ∧ I.signedCell P N ≠ ⊥ ∧ I.signedCell P N ≤ b := by
  classical
  obtain ⟨S, f, _, _, hSb⟩ :=
    exists_finiteSignedCell_below I.generator I.presentation.generates b hb
  obtain ⟨k, hk, hlen, hsep⟩ := I.exists_preparation_cutoff S
  let D : Finset I.Node := (S.filter fun η ↦ η.length = Ordinal.omega0).biUnion
    fun η ↦ (Finset.range k).biUnion fun i ↦
      Finset.univ.image (fun m : Fin 3 ↦ η.restrict i m)
  let T := S ∪ D
  let P := T.filter fun z ↦ f (I.generator z) = true
  let N := T.filter fun z ↦ f (I.generator z) = false
  have hD (z : I.Node) (hz : z ∈ D) :
      ∃ η ∈ S, η.length = Ordinal.omega0 ∧
        ∃ i < k, ∃ m : Fin 3, z = η.restrict i m := by
    simp only [D, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨η, ⟨hη, hηbranch⟩, i, hi, m, rfl⟩ := hz
    exact ⟨η, hη, hηbranch, i, hi, m, rfl⟩
  have hbranch_mem (z : I.Node) (hz : z ∈ T) (hzbranch : z.length = Ordinal.omega0) :
      z ∈ S := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hz
    · obtain ⟨η, hη, hηbranch, i, hi, m, rfl⟩ := hD z hz
      have hfin := (I.branch_restriction_data η hηbranch).1 i m
      exact (ne_of_lt (Ordinal.natCast_lt_omega0 (i + 1))
        (hfin.symm.trans hzbranch)).elim
  have hsupport : I.cellSupport P N = T := by
    ext z
    cases hf : f (I.generator z) <;> simp [Tree.cellSupport, P, N, hf]
  have hdis : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzN
    have hp : f (I.generator z) = true := (Finset.mem_filter.mp hzP).2
    have hn : f (I.generator z) = false := (Finset.mem_filter.mp hzN).2
    exact Bool.noConfusion (hp.symm.trans hn)
  have hnonzero : I.signedCell P N ≠ ⊥ := by
    have hmap : f (I.signedCell P N) = true := by
      simp only [Tree.signedCell, map_inf, map_finset_inf]
      have hp : P.inf (f ∘ I.generator) = true := by
        apply top_unique
        apply Finset.le_inf
        intro z hz
        simp only [Function.comp_apply, (Finset.mem_filter.mp hz).2]
        exact le_rfl
      have hn : N.inf (f ∘ (fun z ↦ (I.generator z)ᶜ)) = true := by
        apply top_unique
        apply Finset.le_inf
        intro z hz
        simp [Function.comp_apply, map_compl', (Finset.mem_filter.mp hz).2]
      rw [hp, hn]
      rfl
    intro hzero
    rw [hzero, map_bot] at hmap
    cases hmap
  refine ⟨P, N, k, ?_, hnonzero, ?_⟩
  · change Disjoint P N ∧ 1 ≤ k ∧ _
    rw [hsupport]
    refine ⟨hdis, hk, ?_, ?_, ?_⟩
    · intro z hz hzfin
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hlen z hz hzfin
      · obtain ⟨η, hη, hηbranch, i, hi, m, rfl⟩ := hD z hz
        rw [(I.branch_restriction_data η hηbranch).1 i m]
        exact_mod_cast (show i + 1 ≤ k by omega)
    · intro η hη hηbranch ζ hζ hζbranch hne
      exact hsep η (hbranch_mem η hη hηbranch) hηbranch
        ζ (hbranch_mem ζ hζ hζbranch) hζbranch hne
    · intro η hη hηbranch i hi m
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨η, Finset.mem_filter.mpr ⟨hbranch_mem η hη hηbranch, hηbranch⟩, ?_⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_range.mpr hi,
        Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩⟩
  · apply le_trans _ hSb
    apply Finset.le_inf
    intro z hz
    have hzT : z ∈ T := Finset.mem_union_left _ hz
    cases hf : f (I.generator z)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact inf_le_of_right_le (Finset.inf_le (Finset.mem_filter.mpr ⟨hzT, hf⟩))
    · simp only [↓reduceIte]
      exact inf_le_of_left_le (Finset.inf_le (Finset.mem_filter.mpr ⟨hzT, hf⟩))

end Paper
