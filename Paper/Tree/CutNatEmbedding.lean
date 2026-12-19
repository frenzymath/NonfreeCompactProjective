import Paper.Tree.SupportCutCardinality

/-!
# Natural-number markers in every support cut above theta

Source: the counting paragraph of Lemma 4.14, page 30, and the cut cardinality
calculation after Definition 4.11, page 27 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper
universe u

/-- Every support cut above theta contains an injective copy of the natural numbers.
Source: Lemma 4.14, page 30, countable metadata in the finite records.

Proof: The cut at theta.ord has cardinality lift(theta), since theta is strictly below
its successor cardinal lambda. Cantor's theorem gives aleph_0 <= theta, so this cut is
infinite and contains an injective natural-number sequence. Include that smaller cut
into the cut at beta using monotonicity of the support bound. Compose the embeddings.
Only the smaller cut needs a strict upper bound; beta itself may equal lambda or even
exceed it. -/
theorem omittedTreeCut_nat_embedding (γ : (Cardinals.lam.{u}).ord.ToType)
    (β : Ordinal.{u}) (hθβ : (Cardinals.theta.{u}).ord ≤ β) :
    Nonempty (ℕ ↪ omittedTreeCut γ β) := by
  have hθlam : (Cardinals.theta.{u}).ord < (Cardinals.lam.{u}).ord :=
    Cardinal.ord_lt_ord.mpr (Order.lt_succ _)
  have hsmall := omittedTreeCut_cardinal γ (Cardinals.theta.{u}).ord le_rfl hθlam
  have hθinf : Cardinal.aleph0 ≤ Cardinals.theta.{u} :=
    Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le
  let : Infinite (omittedTreeCut γ (Cardinals.theta.{u}).ord) :=
    Cardinal.aleph0_le_mk_iff.mp (by
      rw [hsmall]
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u + 1, u}.mpr hθinf)
  let inc : omittedTreeCut γ (Cardinals.theta.{u}).ord ↪ omittedTreeCut γ β :=
    ⟨fun w ↦ ⟨w.val, fun a ha ↦ (w.property ha).trans_le hθβ⟩,
      by
      intro x y h
      exact Subtype.ext (congrArg (fun w : omittedTreeCut γ β ↦ w.val) h)⟩
  exact ⟨(Infinite.natEmbedding _).trans inc⟩

end Paper
