import Paper.CategoryTheory.GlobalFreeCondensed
import Paper.CategoryTheory.GlobalCondensedProjective
import Paper.CategoryTheory.GlobalCondensedCompact
import Mathlib.Topology.Category.Stonean.Basic

/-!
# Transfer of stable bounded compact projectives to the global category

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the two comparison
paragraphs following Proposition 10.16 in §10.5, p. 73, and their application
to Theorem 10.18 on p. 74.

The stable objects are the images of one bounded sheaf under the very same
extension functors used to construct the global category. Nonzeroness is
categorical, projectivity is lifting against all categorical epimorphisms,
and compactness means preservation of filtered colimits by `Hom(P, -)`.

The global diagram universe is explicitly `u`, the universe of the compact
Hausdorff spaces and cardinal bounds. Every such small family of bounds
has a common larger bound by `exists_uncountableStrongLimit_gt_family`.
The auxiliary coefficient universe `u+1` does not enlarge the indexing
universe in this common-bound argument. The second theorem accepts the
stronger bounded compactness in coefficient universe `u+1` already used
by Theorem 10.14 and lowers it using Mathlib's filtered-colimit API.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false in
/-- Stable nonzero compact projectives which are nonfree at every larger
bound give a nonzero compact projective in the global category, nonfree on
every extremally disconnected compact Hausdorff space.

Source: the comparison paragraphs after Proposition 10.16, §10.5, p. 73 of
`literature/nonfree_tree_algebra_lecture.pdf`, used for Theorem 10.18 on p. 74.
No property is required of unrelated representatives: all bounded hypotheses
refer to the actual image of `P` under `globalBoundedExtension`. No fixed
bound is imposed on the Stonean space in the conclusion, including the empty
space. Compactness in both the hypothesis and conclusion concerns diagrams
with object and arrow types in universe `u`.

Proof: First, every bounded inclusion into the global category is fully
faithful. To compute a hom-set between two objects at a fixed bound `α`,
choose a strictly larger strong-limit bound `β`. The common-bound Hom
bijection identifies the global hom-set with bounded morphisms between
their extensions to `β`. Full faithfulness of that extension identifies
these with the original morphisms at `α`. Naturality of the localized unit
shows that this composite is the bounded inclusion's map, proving its full
faithfulness. The same natural unit identifies the global image of `P`
with the global image of its extension to every strictly larger bound.

For compactness, let `D` be any `u`-small filtered global diagram. Apply
`exists_uncountableStrongLimit_gt_family` to its object bounds and `κ`.
This gives a strong-limit `μ` strictly larger than all those bounds and
`κ`. Use the common-bound Hom bijections to transport each object and arrow
of `D` to the bounded category at `μ`. The transported diagram satisfies
identities and composition because the inclusion is faithful; the
transition isomorphisms give a natural identification with `D`. Denote the
extension of `P` at `μ` by `P_μ`, and take the bounded colimit of this
transported diagram. This colimit exists in the bounded abelian sheaf
category.

Its image is a global colimit: for any global cocone, choose a strong-limit
`ν` above `μ` and the cocone vertex's bound. The common-bound bijections
represent its component maps at `ν` and faithfulness represents their
naturality equations. The extension from `μ` to `ν` preserves the bounded
colimit by Proposition 10.16, so there is a unique mediating bounded map at
`ν`. The Hom bijections give exactly one global mediating map. Thus the
image of the bounded colimit has the global universal property, and any
given global colimit is canonically isomorphic to it. At `μ`, compactness
of `P_μ` makes the comparison from the filtered colimit of Hom sets to Hom
into this bounded colimit bijective. Full faithfulness identifies these
Hom sets and all their transition maps with the global ones; hence the
global comparison is bijective as well. This is precisely
`IsFinitelyPresentable.{u}` of the global image of `P`.

For projectivity, take any global epimorphism `e : M → N` and map from the
global image of `P` to `N`. Choose a strictly larger common bound for `κ`
and the two object bounds. Transport the arrows there. The transported
arrow is an epimorphism in the bounded category: equality after it implies
equality after its global image, the given epimorphism cancels, and
faithfulness gives equality of the original bounded arrows. Projectivity
of the extended `P` supplies a bounded lift. The image of this lift, with
the transition isomorphisms, is the required global lift.

For nonzeroness, choose any larger strong-limit bound `μ`. If the global
image were zero, transport this assertion along its transition isomorphism
to the global image of `P_μ`. Restrict its two unique-map properties to
targets in the bounded category at `μ`. Full faithfulness gives unique
bounded maps both into and out of `P_μ`, making `P_μ` zero, contrary to the
bounded hypothesis. This avoids assuming a global additive structure.

Finally, suppose the global image is isomorphic to the global free object
on a Stonean space `X`. Choose a strong-limit `μ` strictly larger than `κ`
and `|X|`. The specified global free comparison identifies that free
object with the image of the actual bounded free sheaf on `X` at `μ`;
the transition isomorphism similarly identifies the global image of `P`
with the image of `P_μ`. Full faithfulness lifts the isomorphism, its
inverse, and their two inverse equations to the bounded category at `μ`.
This is an isomorphism forbidden by the bounded nonfreeness hypothesis,
since `X` remains extremally disconnected there. This contradiction
applies to all Stonean spaces, including the empty one.

The formal compactness proof uses an equivalent shorter variant: start with
any given global colimit cocone and include its vertex in the chosen common
bound. Lift the whole cocone through the fully faithful inclusion and reflect
its colimit property. Bounded compactness then supplies factorization and
eventual equality for the global hom-sets. This proves exactly preservation
of the given filtered colimits, without a separate existence construction.
-/
theorem globalCondensed_comparison {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (P : GlobalBoundedAbelianGroups κ hκ)
    (hstable : ∀ (μ : Cardinal.{u}) (hμ : IsUncountableStrongLimit μ) (h : κ < μ),
      let Pμ := (globalBoundedExtension hκ hμ h).obj P
      ¬ IsZero Pμ ∧ IsFinitelyPresentable.{u} Pμ ∧ Projective Pμ ∧
        ∀ X : TestSpaceCategory μ, ExtremallyDisconnected X.obj →
          ¬ Nonempty (Pμ ≅ freeCondensedAbelian hμ X)) :
    let Pglobal := (globalCondensedInclusion κ hκ).obj P
    ¬ IsZero Pglobal ∧ IsFinitelyPresentable.{u} Pglobal ∧ Projective Pglobal ∧
      ∀ X : Stonean.{u}, ¬ Nonempty (Pglobal ≅ globalFreeCondensedAbelian X.compHaus) := by
  classical
  dsimp only
  refine ⟨?_, globalCondensed_stable_compact hκ P (fun μ hμ h ↦ (hstable μ hμ h).2.1),
    globalCondensed_stable_projective hκ P (fun μ hμ h ↦ (hstable μ hμ h).2.2.1), ?_⟩
  · obtain ⟨μ, hμ, h⟩ := exists_uncountableStrongLimit_gt κ
    intro hz
    let I := globalCondensedInclusion μ hμ
    let Pμ := (globalBoundedExtension hκ hμ h).obj P
    let iP : (globalCondensedInclusion κ hκ).obj P ≅ I.obj Pμ :=
      (globalCondensedExtensionIso hκ hμ h).app P
    exact (hstable μ hμ h).1
      (IsZero.of_full_of_faithful_of_isZero I Pμ (iP.isZero_iff.mp hz))
  · intro X ⟨e⟩
    obtain ⟨μ, hμ, h⟩ := exists_uncountableStrongLimit_gt (max κ (Cardinal.mk X))
    have hκμ : κ < μ := (le_max_left _ _).trans_lt h
    have hX : Cardinal.mk X < μ := (le_max_right _ _).trans_lt h
    let I := globalCondensedInclusion μ hμ
    let Pμ := (globalBoundedExtension hκ hμ hκμ).obj P
    let Xμ : TestSpaceCategory μ := ⟨X.compHaus, hX⟩
    let iP : (globalCondensedInclusion κ hκ).obj P ≅ I.obj Pμ :=
      (globalCondensedExtensionIso hκ hμ hκμ).app P
    let eμ : I.obj Pμ ≅ I.obj (freeCondensedAbelian hμ Xμ) :=
      iP.symm ≪≫ e ≪≫ globalFreeCondensedIso hμ X.compHaus hX
    exact (hstable μ hμ hκμ).2.2.2 Xμ (inferInstance : ExtremallyDisconnected X)
      ⟨I.preimageIso eμ⟩

/-- The comparison theorem with bounded compactness in the coefficient
universe, as supplied by Theorem 10.14.

Source: Theorem 10.14 and the comparison paragraphs of §10.5, pp. 70--73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Bounded compactness in universe `u+1` gives preservation of
`u+1`-small filtered colimits. Mathlib's size-shrinking theorem restricts
this to `u`-small filtered colimits. The filtered-colimit characterization
then gives bounded `IsFinitelyPresentable.{u}`. All other hypotheses are
unchanged, so `globalCondensed_comparison` applies.
-/
theorem globalCondensed_comparison_of_coefficientCompactness {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (P : GlobalBoundedAbelianGroups κ hκ)
    (hstable : ∀ (μ : Cardinal.{u}) (hμ : IsUncountableStrongLimit μ) (h : κ < μ),
      let Pμ := (globalBoundedExtension hκ hμ h).obj P
      ¬ IsZero Pμ ∧ IsFinitelyPresentable.{u+1} Pμ ∧ Projective Pμ ∧
        ∀ X : TestSpaceCategory μ, ExtremallyDisconnected X.obj →
          ¬ Nonempty (Pμ ≅ freeCondensedAbelian hμ X)) :
    let Pglobal := (globalCondensedInclusion κ hκ).obj P
    ¬ IsZero Pglobal ∧ IsFinitelyPresentable.{u} Pglobal ∧ Projective Pglobal ∧
      ∀ X : Stonean.{u}, ¬ Nonempty (Pglobal ≅ globalFreeCondensedAbelian X.compHaus) := by
  apply globalCondensed_comparison hκ P
  intro μ hμ h
  obtain ⟨hnonzero, hcompact, hprojective, hnonfree⟩ := hstable μ hμ h
  refine ⟨hnonzero, ?_, hprojective, hnonfree⟩
  let : IsFinitelyPresentable.{u+1} ((globalBoundedExtension hκ hμ h).obj P) := hcompact
  apply (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize).mpr
  exact preservesFilteredColimitsOfSize_shrink.{u, u+1, u, u+1}
    (coyoneda.obj (op ((globalBoundedExtension hκ hμ h).obj P)))

end Paper
