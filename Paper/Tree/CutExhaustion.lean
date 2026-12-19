import Paper.Tree.StationarySum
import Paper.Tree.FiniteScalarSupport
import Paper.Ordinal.BoundsCofinality
import Mathlib.Data.Fintype.Order

/-!
# Exhaustion of a tagged-tree cut at a stationary endpoint

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.18,
printed page 32. The construction and support cut are those of Definition 4.11.

Proof: Write `J` for the tagged sum omitting the `γ`-summand. For a finite
node, including the root, the support is finite, so cofinality of the sequence
places every support entry below one of its terms. For an infinite node in
`J[δ]`, let `ξ ≠ γ` be its tag and let `δ_w` be the supremum of the scalars
in its unshifted representative. Membership in the cut gives `ξ < δ` and
`δ_w ≤ δ`; membership of that representative in `I_ξ` gives
`δ_w ∈ S_ξ`. Since `δ ∈ S_γ` and the stationary sets are pairwise disjoint,
`δ_w < δ`. Cofinality then gives an index `n` with
`β_n > max {ξ, δ_w}`, placing the node in `J[β_n]`. Conversely, each
`β_n < δ` and cut membership is monotone in the ordinal bound, so
`J[β_n] ⊆ J[δ]`. The root is covered because its support is empty, and the
finite and infinite cases exhaust the node constructors.
-/

noncomputable section

universe u

namespace Paper

/-- If `δ` is in the stationary set assigned to `γ`, every strictly increasing
sequence below `δ` whose ordinal supremum is `δ` exhausts the cut of `J_γ` at
`δ` through its earlier cuts.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.18, printed page 32.
-/
theorem omittedTreeCut_eq_iUnion
    (γ : (Cardinals.lam.{u}).ord.ToType)
    {δ : Ordinal.{u}} (hδ : δ ∈ stationarySuprema γ)
    (β : ℕ → δ.ToType) (hβ : StrictMono β)
    (hβsup : (⨆ n : ℕ, (β n : Ordinal.{u})) = δ) :
    omittedTreeCut γ δ =
      ⋃ n : ℕ, omittedTreeCut γ (β n : Ordinal.{u}) := by
  classical
  have hlam : 0 < (Cardinals.lam.{u}).ord :=
    Cardinal.ord_pos.mpr (Cardinal.succ_pos _)
  have finite_cut_support :
      ∀ (F : Set (Ordinal.{u})), F.Finite →
        (∀ a ∈ F, a < δ) → ∃ n : ℕ, ∀ a ∈ F, a < (β n : Ordinal.{u}) := by
    intro F hF hFδ
    letI := hF.to_subtype
    let chooseN : F → ℕ := fun a ↦
      Classical.choose ((Ordinal.lt_iSup_iff (f := fun n : ℕ => (β n : Ordinal.{u}))).mp (by
        rw [hβsup]
        exact hFδ a.1 a.2))
    have chooseN_spec (a : F) : a.1 < (β (chooseN a) : Ordinal.{u}) := by
      exact Classical.choose_spec ((Ordinal.lt_iSup_iff
        (f := fun n : ℕ => (β n : Ordinal.{u}))).mp (by
          rw [hβsup]
          exact hFδ a.1 a.2))
    obtain ⟨N, hN⟩ := Finite.exists_le chooseN
    refine ⟨N, ?_⟩
    intro a ha
    exact (chooseN_spec ⟨a, ha⟩).trans_le (hβ.monotone (hN ⟨a, ha⟩))
  have endpoint_ne_of_mem {ξ : (omittedTags γ)}
      {s : Ordinal.{u}}
      (hs : s ∈ stationarySuprema
        (Ordinal.ToType.mk ⟨ξ.val, (omittedTags_subset γ) ξ.property⟩)) :
      s ≠ δ := by
    intro hse
    rcases (mem_stationarySuprema_iff γ δ).mp hδ with ⟨dγ, hdγ, hdγeq⟩
    rcases (mem_stationarySuprema_iff
      (Ordinal.ToType.mk ⟨ξ.val, (omittedTags_subset γ) ξ.property⟩) s).mp hs with
      ⟨dξ, hdξ, hdξeq⟩
    have hidx :
        (Ordinal.ToType.mk ⟨ξ.val, (omittedTags_subset γ) ξ.property⟩) ≠ γ := by
      intro heq
      apply ξ.property.2
      have heq' := congrArg
        ((Ordinal.ToType.mk (o := (Cardinals.lam.{u}).ord)).symm) heq
      have heqval := congrArg Subtype.val heq'
      simpa [Ordinal.ToType.toOrd] using heqval
    have hdis := stationaryFamily_spec.2.2 hidx
    have hdeq : dξ = dγ := by
      apply (Ordinal.ToType.mk (o := (Cardinals.lam.{u}).ord)).symm.injective
      apply Subtype.ext
      exact hdξeq.trans (hse.trans hdγeq.symm)
    exact (Set.disjoint_left.mp hdis hdξ) (hdeq ▸ hdγ)
  ext w
  constructor
  · intro hw
    have hwcut := (mem_omittedTreeCut_iff γ δ w).mp hw
    have hcar : w.val ∈ TaggedSum.carrier (Cardinals.lam.{u}).ord
        (omittedTags γ) (stationarySummands (omittedTags γ)
          (omittedTags_subset γ)) := by
      exact w.property
    rcases hcar with hroot | hrep
    · have hsupp : omittedTreeSupport γ w = ∅ := by
        change TaggedSum.support (Cardinals.lam.{u}).ord (omittedTags γ)
          (stationarySummands (omittedTags γ) (omittedTags_subset γ)) w.val = ∅
        simp [hroot, TaggedSum.support]
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rw [mem_omittedTreeCut_iff, hsupp]
      simp
    · obtain ⟨ξ, v, hv, hnv, hshift⟩ := hrep
      have hsupp : omittedTreeSupport γ w = insert ξ.val v.scalarSupport := by
        change TaggedSum.support (Cardinals.lam.{u}).ord (omittedTags γ)
          (stationarySummands (omittedTags γ) (omittedTags_subset γ)) w.val = _
        rw [← hshift]
        exact TaggedSum.support_shift (Cardinals.lam.{u}).ord hlam
          (omittedTags γ) (omittedTags_subset γ)
          (stationarySummands (omittedTags γ) (omittedTags_subset γ)) ξ v hv hnv
      have hξδ : ξ.val < δ := by
        apply hwcut ξ.val
        rw [hsupp]
        exact Set.mem_insert _ _
      cases v with
      | root => exact (hnv rfl).elim
      | terminal ts a =>
          have hfinite : (insert ξ.val (RawNode.terminal ts a).scalarSupport).Finite := by
            exact Set.Finite.insert _ (RawNode.terminal_scalarSupport_finite ts a)
          obtain ⟨n, hn⟩ := finite_cut_support _ hfinite (by
            intro x hx
            exact hwcut x (hsupp ▸ hx))
          refine Set.mem_iUnion.mpr ⟨n, ?_⟩
          rw [mem_omittedTreeCut_iff]
          intro x hx
          exact hn x (hsupp ▸ hx)
      | branch f =>
          have hvf : RawNode.branch f ∈ stationaryTree
              (Ordinal.ToType.mk ⟨ξ.val, (omittedTags_subset γ) ξ.property⟩) := by
            simpa [stationarySummands] using hv
          have hbranch := (branch_mem_stationaryTree_iff
            (Ordinal.ToType.mk ⟨ξ.val, (omittedTags_subset γ) ξ.property⟩) f).mp hvf
          have hsup_le : branchSup f ≤ δ := by
            unfold branchSup
            apply csSup_le (Set.range_nonempty _)
            rintro x ⟨p, rfl⟩
            apply le_of_lt
            apply hwcut
            rw [hsupp]
            exact Set.mem_insert_iff.mpr (Or.inr ⟨p.1, p.2, rfl⟩)
          have hsup_lt : branchSup f < δ := lt_of_le_of_ne hsup_le
            (endpoint_ne_of_mem hbranch.2)
          have hmax : max ξ.val (branchSup f) < δ := max_lt hξδ hsup_lt
          obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff
            (f := fun n : ℕ => (β n : Ordinal.{u}))).mp (by
              rw [hβsup]
              exact hmax)
          refine Set.mem_iUnion.mpr ⟨n, ?_⟩
          rw [mem_omittedTreeCut_iff]
          intro x hx
          rcases (hsupp ▸ hx) with rfl | hx
          · exact (le_max_left _ _).trans_lt hn
          · obtain ⟨p, m, hp⟩ := hx
            have hbound : BddAbove (Set.range (fun q : ℕ × Fin 3 =>
                ((f q.1) q.2).val)) := by
              refine ⟨(Cardinals.lam.{u}).ord, ?_⟩
              rintro y ⟨q, rfl⟩
              exact (f q.1 q.2).property.le
            have hxle : x ≤ branchSup f := by
              rw [← hp]
              exact le_csSup hbound ⟨(p, m), rfl⟩
            exact hxle.trans_lt ((le_max_right _ _).trans_lt hn)
  · intro hw
    rcases Set.mem_iUnion.mp hw with ⟨n, hn⟩
    rw [mem_omittedTreeCut_iff] at hn ⊢
    intro a ha
    exact (hn a ha).trans (Ordinal.ToType.toOrd (β n)).property

end Paper
