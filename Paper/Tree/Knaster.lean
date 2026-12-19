import Mathlib.SetTheory.Cardinal.Pigeonhole
import Paper.Tree.PreparedCellRefinement
import Paper.Tree.PreparedCellCompatibility
import Paper.BooleanAlgebra.Knaster
import Paper.SetTheory.DeltaSystem

/-!
# The Knaster property of tree algebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.17, pages 41–42.
For every tree of Definition 3.3, its Boolean algebra of Definition 3.10 has the
Knaster property of Definition 6.14. The given families are indexed and may contain
repeated elements. Only pairwise compatibility is asserted.
-/

namespace Paper

universe u

/-- Every tree algebra is Knaster.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.17 and its proof,
pages 41–42, with the preparation paragraph following Definition 6.15 on page 41.
This is the three-choice tree algebra with exactly the relations of Definition 3.10.
There is no hypothesis on the size of the tree or its ordinal label set, and the
uncountable family in `IsKnaster` need not have distinct values.

Proof: Choose a nonzero prepared cell below each indexed element using
`exists_prepared_cell_le`. There are countably many preparation cutoffs, so an
uncountable fiber has a common cutoff. Thin its finite supports to an indexed
delta-system. Its finite root has only finitely many sign functions, so another
uncountable fiber has common signs on the root. Distinct retained supports
intersect exactly in that root, hence their signs agree on the intersection.
`preparedCells_inf_ne_bot` gives nonzero meets of their prepared cells.
Monotonicity then gives nonzero meets of the original family members. All
thinning is on indices, so repeated values and repeated supports are retained;
empty supports and the empty root also satisfy the argument.
-/
theorem Tree.isKnaster {L : Set (Ordinal.{u})} (I : Tree L) : IsKnaster I.Algebra := by
  classical
  intro ι hι b hb
  choose P N k hprep hpos hle using fun i ↦ I.exists_prepared_cell_le (b i) (hb i)
  have hunc : ¬ (Set.univ : Set ι).Countable := by
    simpa only [Set.countable_univ_iff] using hι
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ¬ {i | k i = k₀}.Countable := by
    by_contra h
    push Not at h
    apply hunc
    have hcov : (Set.univ : Set ι) ⊆ ⋃ n : ℕ, {i | k i = n} := by
      intro i _
      exact Set.mem_iUnion.mpr ⟨k i, rfl⟩
    exact (Set.countable_iUnion h).mono hcov
  let A₀ : Set ι := {i | k i = k₀}
  let S : ι → Set I.Node := fun i ↦ ↑(I.cellSupport (P i) (N i))
  obtain ⟨A₁, R, hsub, hA₁, hR, hinter⟩ :=
    exists_uncountable_delta_system A₀ hk₀ S
      (fun i ↦ (I.cellSupport (P i) (N i)).finite_toSet)
  let : Fintype R := hR.fintype
  let sign : ι → R → Bool := fun i r ↦ decide (r.val ∈ P i)
  obtain ⟨σ, hσ⟩ : ∃ σ : R → Bool, ¬ {i | i ∈ A₁ ∧ sign i = σ}.Countable := by
    by_contra h
    push Not at h
    apply hA₁
    have hcov : A₁ ⊆ ⋃ σ : R → Bool, {i | i ∈ A₁ ∧ sign i = σ} := by
      intro i hi
      exact Set.mem_iUnion.mpr ⟨sign i, hi, rfl⟩
    exact (Set.countable_iUnion h).mono hcov
  refine ⟨{i | i ∈ A₁ ∧ sign i = σ}, hσ, ?_⟩
  intro i hi j hj hij
  have hi₀ : k i = k₀ := hsub hi.1
  have hj₀ : k j = k₀ := hsub hj.1
  have hci := I.preparedCells_inf_ne_bot
    (hi₀ ▸ hprep i) (hj₀ ▸ hprep j) (hpos i) (hpos j) ?_
  · intro heq
    apply hci
    exact bot_unique ((inf_le_inf (hle i) (hle j)).trans_eq heq)
  · intro z hzi hzj
    have hzR : z ∈ R := by
      rw [← hinter hi.1 hj.1 hij]
      exact ⟨hzi, hzj⟩
    have heq := congrFun (hi.2.trans hj.2.symm) ⟨z, hzR⟩
    exact decide_eq_decide.mp heq

end Paper
