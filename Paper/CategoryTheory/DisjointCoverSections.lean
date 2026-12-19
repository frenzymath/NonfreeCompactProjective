import Paper.CategoryTheory.FiniteCoverTypeSheaf

/-!
# Sections on a disjoint finite cover

Source: Definition 10.2, p. 66 of `literature/nonfree_tree_algebra_lecture.pdf`:
covering a finite disjoint union by its summands identifies sections with tuples.
We state the result for any injective finite cover whose summand images are disjoint.
-/

universe u v w

open CategoryTheory Opposite

namespace Paper

/-- Restriction to an injective disjoint finite cover is bijective on sections.

Source: Definition 10.2, p. 66. Proof: self-overlap projections coincide by injectivity.
Distinct overlaps are empty by disjointness. The empty-cover sheaf condition forces a
unique section over every empty test space, so compatibility there is automatic.
The finite-cover sheaf criterion then gives existence and uniqueness for every tuple.
-/
theorem disjointCoverSections_bijective
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (P : (TestSpaceCategory κ)ᵒᵖ ⥤ Type w)
    (hP : Presieve.IsSheaf (generatedTopology κ hκ) P)
    {J : Type v} [Fintype J] (U : TestSpaceCategory κ)
    (Y : J → TestSpaceCategory κ) (q : ∀ j, Y j ⟶ U)
    (hq : IsCoveringFamily U Y q)
    (hinj : ∀ j, Function.Injective (q j).hom)
    (hdisj : ∀ j k (x : (Y j).obj) (y : (Y k).obj),
      (q j).hom x = (q k).hom y → j = k) :
    Function.Bijective (fun s : P.obj (op U) ↦ fun j ↦ P.map (q j).op s) := by
  have hmatch (m : ∀ j, P.obj (op (Y j))) (j k : J) :
      P.map (testSpaceOverlapFst hκ (q j) (q k)).op (m j) =
        P.map (testSpaceOverlapSnd hκ (q j) (q k)).op (m k) := by
    by_cases hjk : j = k
    · subst k
      have hf : testSpaceOverlapFst hκ (q j) (q j) =
          testSpaceOverlapSnd hκ (q j) (q j) := by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro x
        exact hinj j x.property
      rw [hf]
    · let W := testSpaceOverlap hκ (q j) (q k)
      have hW : IsEmpty W.obj :=
        ⟨fun x ↦ hjk (hdisj j k x.val.1 x.val.2 x.property)⟩
      obtain ⟨s, hs, hu⟩ := (finiteCoverTypeSheafCriterion hκ P).1 hP W
        (fun _ : Empty ↦ W) (fun _ ↦ 𝟙 W) (fun x ↦ (hW.false x).elim)
        (fun j ↦ j.elim) (fun j ↦ j.elim)
      exact (hu _ (fun j ↦ j.elim)).trans (hu _ (fun j ↦ j.elim)).symm
  have hglue (m : ∀ j, P.obj (op (Y j))) :=
    (finiteCoverTypeSheafCriterion hκ P).1 hP U Y q hq m (hmatch m)
  constructor
  · intro s t hst
    obtain ⟨r, hr, hu⟩ := hglue (fun j ↦ P.map (q j).op s)
    exact (hu s (fun _ ↦ rfl)).trans (hu t (fun j ↦ congrFun hst.symm j)).symm
  · intro m
    obtain ⟨s, hs, hu⟩ := hglue m
    exact ⟨s, funext hs⟩

end Paper
