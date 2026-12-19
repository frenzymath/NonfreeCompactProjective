import Paper.Topology.StoneRepresentation

/-!
# Recovering a Stone space from its clopens

Source: Proposition 9.2, pp. 63–64 of `literature/nonfree_tree_algebra_lecture.pdf`.
The evaluation map sends a point to its ultrafilter of clopen neighborhoods. Its image
is closed by compactness and meets every nonempty basic open, so it is surjective.
-/

open Set TopologicalSpace Topology
open scoped Topology

namespace Paper.Stone

variable {X : Type*} [TopologicalSpace X]

/-- Evaluation of clopens at a point is a Boolean character (Proposition 9.2). -/
noncomputable def evaluationHom (x : X) : BoundedLatticeHom (Clopens X) Bool := by
  classical
  exact
    { toFun := fun c ↦ decide (x ∈ c)
      map_bot' := by simp [← SetLike.mem_coe]
      map_top' := by simp [← SetLike.mem_coe]
      map_inf' := fun a b ↦ by
        by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp_all [← SetLike.mem_coe]
      map_sup' := fun a b ↦ by
        by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp_all [← SetLike.mem_coe] }

/-- The point's ultrafilter of clopen neighborhoods (Proposition 9.2). -/
noncomputable def evaluation (x : X) : Stone (Clopens X) := ofHom (evaluationHom x)

/-- The evaluation ultrafilter consists exactly of the clopens containing the point
(Proposition 9.2). -/
@[simp] theorem mem_evaluation (x : X) (c : Clopens X) :
    c ∈ (evaluation x).val ↔ x ∈ c := by
  classical
  simp [evaluation, evaluationHom]

/-- Evaluation respects the clopen bases (Proposition 9.2). -/
theorem continuous_evaluation : Continuous (evaluation (X := X)) := by
  change Continuous[_, generateFrom (range basic)] _
  rw [continuous_generateFrom_iff]
  rintro _ ⟨c, rfl⟩
  convert c.isOpen using 1
  ext x
  exact mem_evaluation x c

/-- Clopen separation makes evaluation injective (Proposition 9.2). -/
theorem evaluation_injective [TotallySeparatedSpace X] :
    Function.Injective (evaluation (X := X)) := by
  intro x y h
  by_contra hxy
  obtain ⟨c, hc, hx, hy⟩ := exists_isClopen_of_totally_separated hxy
  have hm := (mem_evaluation x (⟨c, hc⟩ : Clopens X)).mpr hx
  rw [h] at hm
  exact hy ((mem_evaluation y ⟨c, hc⟩).mp hm)

/-- Compactness makes evaluation surjective (Proposition 9.2).

Proof: its range is closed in the Hausdorff Stone space. If it misses an ultrafilter,
choose a basic neighborhood disjoint from its range. The corresponding clopen of `X`
is nonzero since it belongs to that ultrafilter, hence has a point. Evaluation at that
point lies in the supposedly disjoint basic neighborhood, a contradiction. -/
theorem evaluation_surjective [CompactSpace X] :
    Function.Surjective (evaluation (X := X)) := by
  intro U
  by_contra h
  have hc : IsClosed (range (evaluation (X := X))) :=
    (isCompact_range continuous_evaluation).isClosed
  obtain ⟨_, ⟨c, rfl⟩, hUc, hdis⟩ := isTopologicalBasis_basic.exists_subset_of_mem_open h
    hc.isOpen_compl
  have hn : (c : Set X).Nonempty := by
    by_contra hn
    have hz : c = ⊥ := Clopens.ext (Set.not_nonempty_iff_eq_empty.mp hn)
    simp [hz] at hUc
  obtain ⟨x, hx⟩ := hn
  exact hdis ((mem_evaluation x c).mpr hx) ⟨x, rfl⟩

/-- The canonical homeomorphism recovering a Stone space (Proposition 9.2). -/
noncomputable def evaluationHomeomorph (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] : X ≃ₜ Stone (Clopens X) :=
  (continuous_evaluation.isClosedEmbedding evaluation_injective).isEmbedding
    |>.toHomeomorphOfSurjective evaluation_surjective

/-- The recovery of a Stone space in Proposition 9.2, pp. 63–64 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: evaluation records exactly the clopens containing each point. It is continuous
on the indicated bases and injective by clopen separation. Its compact image is closed
and meets every nonempty basic open; hence it is onto. A continuous bijection from
compact to Hausdorff is a homeomorphism. -/
theorem recovery (X : Profinite) :
    ∃ e : X ≃ₜ Stone (Clopens X), ∀ (x : X) (c : Clopens X), c ∈ (e x).val ↔ x ∈ c :=
  ⟨evaluationHomeomorph X, mem_evaluation⟩

end Paper.Stone
