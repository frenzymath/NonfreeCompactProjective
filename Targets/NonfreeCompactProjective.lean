import Paper.CategoryTheory.FreeSplitKernelExtension
import Paper.CategoryTheory.GlobalCondensedComparison
import Targets.TopologicalCriterion
import Targets.RetractionOfSpaces

/-!
# A nonfree compact projective condensed abelian group

Source: Theorem 10.18, printed p. 74 of
`literature/nonfree_tree_algebra_lecture.pdf`, and the comparison paragraphs
following Proposition 10.16 on printed p. 73.

The category and free objects are the global constructions of §10.5. The
quantifier over `Stonean` spaces has no fixed cardinal bound. Compactness
concerns filtered diagrams small in the universe `u` of test spaces; the
larger coefficient universe in the bounded representatives is auxiliary.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace Paper

/-- There is a nonzero compact projective condensed abelian group which is
not free on any extremally disconnected compact Hausdorff space.

Source: Theorem 10.18, printed p. 74 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Here `GlobalCondensedCategory` is the category assembled from all strong-limit
bounded categories, and `globalFreeCondensedAbelian` is the global free object
of Definition 10.4 and §10.5. Nonzeroness is categorical, `¬ IsZero P`.
`IsFinitelyPresentable.{u}` expresses the filtered-colimit definition of
compactness in Definition 10.5 for small diagrams. `Projective` is its
epimorphism-lifting definition. Every extremally disconnected compact
Hausdorff space in the test-space universe is an object of `Stonean.{u}`;
in particular, the final quantifier includes the empty space.

Proof: Proposition 10.17 supplies nonempty Stonean spaces `S` and `T`, with
maps `r : S → T` and `i : T → S` satisfying `r ∘ i = id`, density of the
complement of `i(T)`, and the clopen-surjection obstruction of Definition
10.13. Choose an uncountable strong-limit bound above both cardinalities,
using the power-set iteration of Definition 10.1. Theorem 10.14 gives the
nonzero compact projective split kernel `P = ker(Z[r])` at this bound, and
excludes an isomorphism with `Z[X]` for every Stonean test space at the bound.

At each larger strong-limit bound, Proposition 10.16 identifies the images
of the two free objects and their maps with the free objects and maps from
the same `S`, `T`, `r`, and `i`. Preservation of split kernels therefore
identifies the image of `P` with the same split-kernel construction there.
The hypotheses on the spaces are unchanged, so Theorem 10.14 gives the same
nonzeroness, compactness, projectivity, and nonfreeness at every larger bound.
Let the required global object be the image of the original `P`.

For a small filtered diagram and this object, the common-bound construction
of §10.5 places all their data at one larger strong-limit bound. Colimits
computed there remain colimits after further enlargement by Proposition
10.16. Every global cocone is represented after such an enlargement, so this
is also the global colimit universal property. Bounded compactness gives the
bijection between maps from `P` into that colimit and the filtered colimit
of maps from `P` into its stages. The common-bound identifications of hom-sets
give the same bijection globally, proving compactness.

Given a global epimorphism and a map from `P` to its target, place these
objects and maps at a common larger bound. The represented arrow remains
epic: equality after composing with it implies equality of the corresponding
global maps, and faithfulness then reflects this equality at the bound.
Bounded projectivity supplies a lift, whose global image is the desired
lift. The global object is nonzero because full faithfulness would reflect
its being a zero object to the nonzero bounded representative.

Finally, if it were globally isomorphic to `Z[X]` for a Stonean space `X`,
choose a common larger bound containing `X` and the original data. The
global free-object comparison and full faithfulness would turn that
isomorphism into an isomorphism between the bounded split kernel and the
bounded `Z[X]`. Theorem 10.14 at that bound forbids this. This argument
also includes the empty `X`, whose global free object is zero.
-/
theorem exists_nonfree_compact_projective :
    ∃ P : GlobalCondensedCategory.{u},
      ¬ IsZero P ∧ IsFinitelyPresentable.{u} P ∧ Projective P ∧
        ∀ X : Stonean.{u},
          ¬ Nonempty (P ≅ globalFreeCondensedAbelian (Stonean.toCompHaus.obj X)) := by
  classical
  obtain ⟨S, T, i, r, hobs⟩ := exists_retractClopenObstruction.{u}
  obtain ⟨κ, hκ, hbound⟩ :=
    exists_uncountableStrongLimit_gt (max (Cardinal.mk S) (Cardinal.mk T))
  let Sκ : TestSpaceCategory κ := ⟨S.compHaus, (le_max_left _ _).trans_lt hbound⟩
  let Tκ : TestSpaceCategory κ := ⟨T.compHaus, (le_max_right _ _).trans_lt hbound⟩
  let iκ : Tκ ⟶ Sκ := ObjectProperty.homMk (CompHausLike.ofHom _ i)
  let rκ : Sκ ⟶ Tκ := ObjectProperty.homMk (CompHausLike.ofHom _ r)
  have hir : iκ ≫ rκ = 𝟙 Tκ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    exact hobs.retract
  let P := kernel (freeCondensedMap hκ rκ)
  refine ⟨(globalCondensedInclusion κ hκ).obj P, ?_⟩
  apply globalCondensed_comparison_of_coefficientCompactness hκ P
  intro μ hμ h
  let j := boundedSiteInclusion h.le
  let Sμ := j.obj Sκ
  let Tμ := j.obj Tκ
  let iμ := j.map iκ
  let rμ := j.map rκ
  let : ExtremallyDisconnected Sμ.obj := inferInstanceAs (ExtremallyDisconnected S)
  let : ExtremallyDisconnected Tμ.obj := inferInstanceAs (ExtremallyDisconnected T)
  let Q := kernel (freeCondensedMap hμ rμ)
  have hobsμ : RetractClopenObstruction
      (S := Stonean.of Sμ.obj) (T := Stonean.of Tμ.obj)
      (ConcreteCategory.hom (C := CompHaus) iμ.hom)
      (ConcreteCategory.hom (C := CompHaus) rμ.hom) := hobs
  obtain ⟨hzero, hcompact, hprojective, _, hnonfree⟩ :=
    topologicalCriterion hμ Sμ Tμ iμ rμ hobsμ
  let e : (globalBoundedExtension hκ hμ h).obj P ≅ Q :=
    globalBoundedExtension_freeKernelIso hκ hμ h iκ rκ hir
  let : IsFinitelyPresentable.{u+1} Q := hcompact
  let : Fact Cardinal.aleph0.{u+1}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨fun hz ↦ hzero (hz.of_iso e.symm),
    isCardinalPresentable_of_iso e.symm Cardinal.aleph0.{u+1},
    Projective.of_iso e.symm hprojective, ?_⟩
  intro X hX ⟨φ⟩
  exact hnonfree X hX ⟨e.symm ≪≫ φ⟩

/-- Theorem 10.18 using only the object part of the global free construction.
This is definitionally the same proposition as `exists_nonfree_compact_projective`; avoiding
its functor-valued abbreviation keeps the standalone statement independent of the map laws. -/
theorem exists_nonfree_compact_projective_global :
    ∃ P : GlobalCondensedCategory.{u},
      ¬ IsZero P ∧ IsFinitelyPresentable.{u} P ∧ Projective P ∧
        ∀ X : Stonean.{u}, ¬ Nonempty (P ≅ globalFreeObject X.compHaus) :=
  exists_nonfree_compact_projective

end Paper
