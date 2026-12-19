import Targets.ConditionalExclusion
import Targets.ThreeSimilarSuccessors

/-!
# Exclusion of the omitted stationary tree algebra

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 5.1 and its proof,
printed page 35. The notation `E_gamma = BA(I_gamma)` and `J_gamma` is fixed on page 34,
using the stationary trees of Definition 4.10 and their tagged sums in Definition 4.11.

An ordinary representation over the other trees, finite on a dense subalgebra, excludes
an embedding of the omitted tree algebra. The alphabet may be any countable alphabet;
the target Boolean algebra need not be complete or nontrivial.
-/

namespace Paper

universe u v w

/-- The omitted tree algebra cannot embed into an algebra ordinarily represented over
the other trees with finite codes on a dense Boolean subalgebra.

Source: Proposition 5.1 and its proof, printed page 35 of
`literature/nonfree_tree_algebra_lecture.pdf`; the family is fixed on printed page 34.

The index type expresses `gamma < lambda` for the fixed Section 4 cardinal parameters.
The source is exactly `BA(I_gamma)` and the parameter tree is exactly `J_gamma`, the
tagged sum omitting `I_gamma`. Only members of `S` must have finite codes; codes outside
`S` may be countable. An embedding preserves the finite Boolean operations and is
injective, with no requirement to preserve arbitrary joins.

Proof: Fix `gamma`, the code alphabet, the representation `c`, and the dense subalgebra
`S`. Lemma 4.20 applied to `I_gamma` and `J_gamma` says that every assignment of codes
over `J_gamma` to all nodes of `I_gamma`, finite on its infinite branches, has a branch
`eta` and a natural level `n` such that the three pairs consisting of its branch code
and the codes of its three level-`n` restrictions are similar. This is precisely the
code-assignment hypothesis of Proposition 3.29, with source tree `I_gamma` and parameter
tree `J_gamma`. Apply that proposition to `c`, its ordinariness, the density of `S`, and
the finiteness of `c` on `S`. It concludes that there is no injective Boolean
homomorphism from `BA(I_gamma)` to `C`, which is the asserted nonembedding.
-/
theorem no_embedding_of_ordinaryRepresentation
    (γ : (Cardinals.lam.{u}).ord.ToType) (A : CodeAlphabet.{v})
    {C : Type w} [BooleanAlgebra C]
    (c : CodeRepresentation.Assignment (omittedStationaryTree γ) A C)
    (hc : CodeRepresentation.IsOrdinary c)
    (S : BooleanSubalgebra C) (hS : IsDenseSubalgebra S)
    (hfinite : CodeRepresentation.IsFiniteOnSubalgebra c S) :
    ¬ ∃ h : BoundedLatticeHom (stationaryTree γ).Algebra C, IsBooleanEmbedding h := by
  exact (stationaryTree γ).conditional_exclusion (omittedStationaryTree γ) A
    (three_similar_successors γ A) c hc S hS hfinite

end Paper
