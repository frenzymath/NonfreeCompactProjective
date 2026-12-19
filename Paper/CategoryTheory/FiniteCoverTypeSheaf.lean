import Paper.CategoryTheory.OverlapCompatibility
import Paper.Topology.GeneratedTopology

universe u v w

open CategoryTheory Opposite

namespace Paper

/-- The finite-cover gluing criterion for type-valued presheaves on the bounded site.

Source: Definition 10.2, p. 66 of `literature/nonfree_tree_algebra_lecture.pdf`.
Apply Mathlib's coverage criterion and its explicit-arrow matching-family
criterion, identifying matching with equality on the bounded overlaps.
A finite index type in any universe can be reindexed by `Fin (Fintype.card J)`;
this does not change the presieve or the gluing property, and includes the
empty family without an exception.
-/
theorem finiteCoverTypeSheafCriterion {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (P : (TestSpaceCategory κ)ᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (generatedTopology κ hκ) P ↔
      ∀ {J : Type v} [Fintype J]
        (U : TestSpaceCategory κ) (Uj : J → TestSpaceCategory κ)
        (q : ∀ j, Uj j ⟶ U), IsCoveringFamily U Uj q →
        ∀ (m : ∀ j, P.obj (op (Uj j))),
          (∀ j k,
            P.map (testSpaceOverlapFst hκ (q j) (q k)).op (m j) =
              P.map (testSpaceOverlapSnd hκ (q j) (q k)).op (m k)) →
          ∃! s : P.obj (op U), ∀ j, P.map (q j).op s = m j := by
  classical
  rw [generatedTopology, Presieve.isSheaf_coverage]
  constructor
  · intro h J _ U Uj q hq m hm
    let e := Fintype.equivFin J
    have hR : Presieve.ofArrows Uj q ∈ coveringCoverage κ hκ U := by
      refine ⟨Fin (Fintype.card J), inferInstance, (fun j ↦ Uj (e.symm j)),
        (fun j ↦ q (e.symm j)), ?_, ?_⟩
      · intro x
        obtain ⟨j, y, hy⟩ := hq x
        obtain ⟨i, rfl⟩ := e.symm.surjective j
        exact ⟨i, y, hy⟩
      · exact (Presieve.ofArrows_comp_eq_of_surjective q e.symm.surjective).symm
    exact (Presieve.isSheafFor_arrows_iff P q).1 (h _ hR) m
      ((overlapCompatibility_iff hκ P q m).2 hm)
  · intro h U R hR
    obtain ⟨J, inst, Uj, q, hq, rfl⟩ := hR
    rw [Presieve.isSheafFor_arrows_iff]
    intro m hm
    let J' := ULift.{v} J
    let Uj' : J' → TestSpaceCategory κ := fun j ↦ Uj j.down
    let q' : ∀ j, Uj' j ⟶ U := fun j ↦ q j.down
    obtain ⟨s, hs, hu⟩ := h U Uj' q' (fun x ↦ by
      obtain ⟨j, y, hy⟩ := hq x
      exact ⟨⟨j⟩, y, hy⟩) (fun j ↦ m j.down)
      (fun j k ↦ (overlapCompatibility_iff hκ P q m).1 hm j.down k.down)
    exact ⟨s, fun j ↦ hs ⟨j⟩, fun t ht ↦ hu t (fun j ↦ ht j.down)⟩

end Paper
