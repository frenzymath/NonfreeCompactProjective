import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique
import Paper.CategoryTheory.BoundedSiteAdjunction
import Paper.CategoryTheory.BoundedSiteUnitIso

/-!
# Full faithfulness of extension between bounded test sites

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.16,
pp. 72--73, especially the final sentence of the unit argument on p. 73.

The extension is characterized here as a left adjoint to the already defined
restriction functor. This statement therefore applies to the paper's
left-Kan-extension-and-sheafification construction, independently of the choice
of left adjoint. Existence of that construction and its adjunction are separate
nodes of the proof.
-/

universe u

open CategoryTheory

namespace Paper

/-- Every left adjoint to restriction from the larger bounded test site is
full and faithful.

Source: Proposition 10.16, proof on pp. 72--73 of
`literature/nonfree_tree_algebra_lecture.pdf`, final sentence of the unit
argument. The conjunction uses Mathlib's `Functor.Full` and `Functor.Faithful`
properties, so it says that the map on every Hom set is a bijection.

Proof: Let `L₀` be the left Kan extension followed by sheafification constructed
in `paper-10.16-left-kan`. The adjunction node gives `L₀ ⊣ restriction`, and
`paper-10.16-unit-iso` shows that each component of its unit is an isomorphism.
The latter proof uses the terminal pointwise Kan index on a smaller test space,
refinement of larger covers by smaller test spaces, and the local existence
and local equality properties of sheafification. Hence its unit is an
isomorphism of functors. By the invertible-unit criterion for an adjunction,
`L₀` is full and faithful.

For the given adjunction `adj`, uniqueness of left adjoints to the same
restriction functor provides a natural isomorphism `L₀ ≅ L`. On Hom sets,
naturality expresses the map induced by `L` as the map induced by `L₀`
conjugated by the two object components of that isomorphism. Those
conjugations are bijections, so `L` is full and faithful as well.
-/
theorem boundedSite_leftAdjoint_full_faithful
    {κ κ' : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (hκ' : IsUncountableStrongLimit κ')
    (hκκ' : κ < κ')
    (L : CondensedAbelianGroups κ hκ ⥤ CondensedAbelianGroups κ' hκ')
    (adj : L ⊣ boundedSiteRestriction hκ hκ' hκκ') :
    L.Full ∧ L.Faithful := by
  obtain ⟨adj₀, hunit⟩ := boundedSiteExtensionAdjunction_exists hκ hκ' hκκ'
  have : ∀ F, IsIso (adj₀.unit.app F) := fun F ↦ by
    rw [hunit F]
    exact boundedSiteExtensionUnit_isIso hκ hκ' hκκ' F
  have : IsIso adj₀.unit := NatIso.isIso_of_isIso_app _
  let hL := adj₀.fullyFaithfulLOfIsIsoUnit.ofIso (adj₀.leftAdjointUniq adj)
  exact ⟨hL.full, hL.faithful⟩

end Paper
