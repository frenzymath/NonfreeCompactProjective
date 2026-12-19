import Paper.Topology.GeneratedTopology

/-!
# Finite covers inside covering sieves on the bounded site

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definitions 10.1--10.2,
pp. 65--66, and the use of finite covering families in Proposition 10.9, p. 69.
-/

universe u

open CategoryTheory

namespace Paper

/-- Every covering sieve on the bounded test site contains a finite jointly
surjective family.

Source: Definitions 10.1--10.2 and the proof of Proposition 10.9 in
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 65--66 and 69.

Proof: Induct on the saturation defining the generated topology. For a generating
presieve use its given finite covering family, reindexed by `Fin` of its cardinality.
For the top sieve use the singleton identity family. In a transitivity step, take
a finite family in the first sieve by induction. For each of its arrows take a finite
family in the pullback of the desired sieve by induction. The composites are indexed
by a finite dependent sum, remain jointly surjective, and belong to the desired sieve.
Reindex this dependent sum by `Fin` of its cardinality. Empty families are included.
-/
theorem exists_finiteCover_of_mem_generatedTopology {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) {X : TestSpaceCategory κ} (S : Sieve X)
    (hS : S ∈ generatedTopology κ hκ X) :
    ∃ (k : ℕ) (U : Fin k → TestSpaceCategory κ) (p : ∀ j, U j ⟶ X),
      IsCoveringFamily X U p ∧ ∀ j, S (p j) := by
  classical
  change Coverage.Saturate (coveringCoverage κ hκ) X S at hS
  induction hS with
  | of X R hR =>
    obtain ⟨J, inst, U, p, hp, rfl⟩ := hR
    let e := (Fintype.equivFin J).symm
    refine ⟨Fintype.card J, (fun j ↦ U (e j)), (fun j ↦ p (e j)), ?_, ?_⟩
    · intro x
      obtain ⟨j, y, hy⟩ := hp x
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨i, y, hy⟩
    · intro j
      exact Sieve.le_generate _ _ _ (Presieve.ofArrows.mk (e j))
  | top X =>
    refine ⟨1, (fun _ ↦ X), (fun _ ↦ 𝟙 X), ?_, ?_⟩
    · intro x
      exact ⟨0, x, rfl⟩
    · intro j
      trivial
  | transitive X R S _ _ ihR ihS =>
    obtain ⟨k, U, p, hp, hm⟩ := ihR
    choose l V q hq hs using fun j ↦ ihS (hm j)
    let I := Σ j : Fin k, Fin (l j)
    let W : I → TestSpaceCategory κ := fun i ↦ V i.1 i.2
    let r : ∀ i, W i ⟶ X := fun i ↦ q i.1 i.2 ≫ p i.1
    have hr : IsCoveringFamily X W r := by
      intro x
      obtain ⟨j, y, hy⟩ := hp x
      obtain ⟨a, z, hz⟩ := hq j y
      exact ⟨⟨j, a⟩, z, by change (p j).hom ((q j a).hom z) = x; rw [hz, hy]⟩
    let e := (Fintype.equivFin I).symm
    refine ⟨Fintype.card I, (fun i ↦ W (e i)), (fun i ↦ r (e i)), ?_, ?_⟩
    · intro x
      obtain ⟨j, y, hy⟩ := hr x
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨i, y, hy⟩
    · intro i
      exact hs (e i).1 (e i).2

end Paper
