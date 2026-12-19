import Mathlib.CategoryTheory.Sites.CoverLifting
import Paper.Topology.FiniteCoverBasis
import Paper.Topology.SmallCoverRefinement

/-!
# Cocontinuity of the bounded-site inclusion

Source: Lemma 10.15 and the unit argument of Proposition 10.16 in
`literature/nonfree_tree_algebra_lecture.pdf`, printed pp. 72--73.
-/

universe u

open CategoryTheory

namespace Paper

/-- The inclusion of bounded sites lifts covering sieves.

Source: Lemma 10.15 and its application in Proposition 10.16, pp. 72--73.
Proof: extract a finite covering family from the larger covering sieve, refine
it by smaller spaces using Lemma 10.15, and use downward closure of the sieve
to put every refining arrow in its functor pullback. That smaller covering
family generates a covering sieve contained in the pullback.
-/
theorem boundedSiteInclusion_isCocontinuous
    {κ κ' : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ') (hκκ' : κ < κ') :
    (boundedSiteInclusion hκκ'.le).IsCocontinuous
      (generatedTopology κ hκ.1.le) (generatedTopology κ' hκ'.1.le) := by
  constructor
  intro U S hS
  obtain ⟨n, Y, q, hq, hmem⟩ :=
    exists_finiteCover_of_mem_generatedTopology hκ'.1.le S hS
  obtain ⟨m, V, p, hp, hfac⟩ := exists_small_cover_refinement hκ hκ' hκκ' Y q hq
  apply (coveringCoverage κ hκ.1.le).mem_toGrothendieck_sieves_of_superset
    (R := Presieve.ofArrows V p)
  · intro W f hf
    obtain ⟨a⟩ := hf
    obtain ⟨i, g, hg⟩ := hfac a
    change S ((boundedSiteInclusion hκκ'.le).map (p a))
    rw [← hg]
    exact S.downward_closed (hmem i) g
  · exact ⟨Fin m, inferInstance, V, p, hp, rfl⟩

end Paper
