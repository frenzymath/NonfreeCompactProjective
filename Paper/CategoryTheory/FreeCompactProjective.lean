import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Topology.ExtremallyDisconnected
import Paper.CategoryTheory.FreeCondensed
import Paper.CategoryTheory.FreeEvaluation
import Paper.CategoryTheory.FilteredEvaluation
import Paper.CategoryTheory.ExtremallyDisconnectedEvaluation

/-!
# Compact projectivity of free condensed abelian groups

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.9, p. 69,
with the notions of compact and projective from Definition 10.5, p. 67.

The site and the free object retain the same uncountable strong-limit bound `κ`.
Mathlib's `IsFinitelyPresentable` means preservation of filtered colimits by
`Hom(Z[X], -)`. The diagram universe is `u+1`, the universe of the coefficient
groups and of morphisms in this sheaf category. Projectivity uses categorical
epimorphisms. Empty test spaces are included.
-/

universe u

open CategoryTheory

namespace Paper

/-- The free condensed abelian group on an extremally disconnected test space
is compact and projective in the category at the fixed bound `κ`.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.9 and its
proof, p. 69; Definitions 10.4--10.5, p. 67.

Proof: For an epimorphism `q : M ⟶ N`, its sheaf cokernel is the sheafification
of the presheaf of objectwise cokernels. This sheaf is zero, so local equality
under sheafification implies that every section `n ∈ N(X)` has lifts in `M`
over a finite covering family of `X`. Form the finite disjoint union of the
cover members and its continuous surjection to `X`. Lemma 10.8 supplies a
section, since `X` is extremally disconnected. Its inverse images of the
summands form a disjoint clopen partition of `X`, and pulling back the local
lifts gives lifts on these pieces. The pieces are test spaces: they are
closed subspaces of compact Hausdorff `X` and have cardinality at most `|X|`.
Their lifts agree on all overlaps, which are empty, and therefore glue to a
section of `M(X)` mapping to `n`. Thus evaluation at `X` sends every
categorical epimorphism to a surjection. The natural bijection
`Hom(Z[X], M) ≃ M(X)` of Definition 10.4 converts this assertion into the
lifting property `Projective Z[X]`.

For compactness, form the objectwise colimit of a small filtered diagram of
sheaves. The equalizer condition for each covering family uses only finite
products and an equalizer, because the family and its set of pairs are
finite. Filtered colimits of abelian groups commute with these finite
limits: finitely many sections have representatives at a common stage, and
finitely many compatibility or equality relations hold at a common later
stage. Hence this objectwise colimit satisfies the sheaf condition. Its
presheaf colimit universal property also gives the colimit universal
property among sheaves. Evaluation at `X` therefore preserves filtered
colimits. Applying the same natural free-evaluation bijection identifies
the comparison for `Hom(Z[X], -)` with the comparison for evaluation at
`X`. It is bijective, which is `IsFinitelyPresentable.{u+1} Z[X]` by
Mathlib's filtered-colimit characterization. If `X` is empty, the sheaf
condition on the empty cover makes every value at `X` the zero group; the
same argument applies and `Z[X]` is the zero object.
-/
theorem freeCondensedAbelian_compact_projective {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (X : TestSpaceCategory κ)
    [ExtremallyDisconnected X.obj] :
    IsFinitelyPresentable.{u+1} (freeCondensedAbelian hκ X) ∧
      Projective (freeCondensedAbelian hκ X) := by
  constructor
  · rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
    let E := sheafToPresheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} ⋙
      (evaluation (TestSpaceCategory κ)ᵒᵖ AddCommGrpCat.{u+1}).obj (Opposite.op X) ⋙
      forget AddCommGrpCat.{u+1}
    let e : coyoneda.obj (Opposite.op (freeCondensedAbelian hκ X)) ≅ E :=
      NatIso.ofComponents (fun M ↦ (freeCondensedHomEquiv hκ X M).toIso) (by
        intro M N φ
        ext g
        rfl)
    let : CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{u+1, u+1} E :=
      sheafEvaluation_preservesFilteredColimits hκ X
    constructor
    intro J _ _
    exact CategoryTheory.Limits.preservesColimitsOfShape_of_natIso e.symm
  · constructor
    intro E N f e _
    obtain ⟨m, hm⟩ := evaluation_surjective_of_extremallyDisconnected hκ e X
      (freeCondensedHomEquiv hκ X N f)
    refine ⟨(freeCondensedHomEquiv hκ X E).symm m, ?_⟩
    apply (freeCondensedHomEquiv hκ X N).injective
    rw [freeCondensedHomEquiv_naturality_right]
    simpa using hm

end Paper
