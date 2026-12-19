import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Separation.Hausdorff
import Paper.Topology.FiniteLocallyClosedCover

/-!
# Clopen surjections from finitely many partial sections

Source: Theorem 10.14, Step 2, p. 71 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- A finite family of branch pairs covering the target off a closed forbidden
set yields a surjection between nonempty clopens.

Source: Theorem 10.14, Step 2, p. 71. Branches have been extended from their
clopen domains by constants, which does not affect the covering property.
Proof: the sets `f(t) ∉ R` and `g(f(t)) = t` are respectively open and closed.
Their intersections form a finite locally closed cover. One has nonempty
interior. At a point of this interior choose a clopen neighborhood `C₀` of
its `f`-image avoiding `R`, then a nonempty clopen `V` inside the interior
and `f⁻¹(C₀)`. The clopen `C = C₀ ∩ g⁻¹(V)` maps onto `V`, with `f|V`
providing a preimage of every point.
-/
theorem exists_clopen_surjection_of_finite_branch_pairs
    {S T J : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [ZeroDimensionalSpace S] [ZeroDimensionalSpace T] [T2Space T]
    [Nonempty T] [Finite J] (R : Set S) (hR : IsClosed R)
    (f : J → C(T, S)) (g : J → C(S, T))
    (hcover : ∀ t, ∃ j, f j t ∉ R ∧ g j (f j t) = t) :
    ∃ (C : Set S) (V : Set T),
      IsClopen C ∧ C.Nonempty ∧ IsClopen V ∧ V.Nonempty ∧
        Disjoint C R ∧ ∃ q : C(C, V), Function.Surjective q := by
  let A : J → Set T := fun j ↦ {t | f j t ∉ R ∧ g j (f j t) = t}
  have hA : ∀ j, IsLocallyClosed (A j) := by
    intro j
    exact ⟨(f j) ⁻¹' Rᶜ, {t | g j (f j t) = t},
      (hR.isOpen_compl.preimage (f j).continuous),
      isClosed_eq ((g j).continuous.comp (f j).continuous) continuous_id, rfl⟩
  have hcov : (⋃ j, A j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨j, hj⟩ := hcover t
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨j, t₀, ht₀⟩ :=
    exists_nonempty_interior_of_finite_locally_closed_cover A hA hcov
  have hat₀ := interior_subset ht₀
  obtain ⟨C₀, hC₀, hs₀, hC₀R⟩ :=
    exists_isClopen_mem_of_isOpen hR.isOpen_compl hat₀.1
  obtain ⟨V, hV, htV, hVsub⟩ := exists_isClopen_mem_of_isOpen
    (isOpen_interior.inter (hC₀.isOpen.preimage (f j).continuous)) ⟨ht₀, hs₀⟩
  let C : Set S := C₀ ∩ (g j) ⁻¹' V
  have hC : IsClopen C := hC₀.inter (hV.preimage (g j).continuous)
  let q : C(C, V) :=
    ⟨fun c ↦ ⟨g j c, c.property.2⟩,
      ((g j).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hsurj : Function.Surjective q := by
    intro v
    have hv := hVsub v.property
    have hgf : g j (f j v) = v := (interior_subset hv.1).2
    refine ⟨⟨f j v, hv.2, ?_⟩, ?_⟩
    · change g j (f j v) ∈ V
      rw [hgf]
      exact v.property
    · exact Subtype.ext hgf
  have hCn : C.Nonempty := by
    obtain ⟨c, _⟩ := hsurj ⟨t₀, htV⟩
    exact ⟨c, c.property⟩
  refine ⟨C, V, hC, hCn, hV, ⟨t₀, htV⟩, ?_, q, hsurj⟩
  exact Set.disjoint_left.mpr fun _ hc hr ↦ hC₀R hc.1 hr

end Paper
