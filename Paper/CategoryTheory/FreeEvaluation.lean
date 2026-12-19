import Paper.CategoryTheory.FreeCondensed
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# The free condensed abelian group represents evaluation

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the calculation with `F_Y`
on p. 66 and the universal-property paragraph after Definition 10.4 on p. 67.

The canonical map evaluates a sheaf morphism at the sheafified generator of the
identity of `Y`. Its inverse sends the generator `[f : U ⟶ Y]` to restriction
along `f`. The equivalence is natural both in the sheaf and in the test space.
All objects use the same fixed cardinal bound and the auxiliary coefficient
universe of `freeCondensedAbelian`. No nonemptiness, extremal disconnectedness,
or injectivity of the sheafification unit is assumed.
-/

universe u

open CategoryTheory Opposite

namespace Paper

/-- Evaluation of a morphism `Z[Y] ⟶ M` on the identity generator over `Y`.

Source: the calculation with `F_Y` on p. 66 and the universal property after
Definition 10.4 on p. 67 of `literature/nonfree_tree_algebra_lecture.pdf`.
This uses the actual sheafified bracket, including at an empty test space.
-/
noncomputable def freeCondensedEvaluation {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ)
    (M : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
    (g : freeCondensedAbelian hκ Y ⟶ M) : M.obj.obj (op Y) :=
  g.hom.app (op Y) (freeCondensedBracket hκ Y Y (𝟙 Y))

/-- The canonical evaluation map `Hom(Z[Y], M) → M(Y)` is bijective.

Source: the calculation with `F_Y` on p. 66 and the paragraph after Definition
10.4 on p. 67 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Given a section `m ∈ M(Y)`, send the generator for each map `f : U ⟶ Y`
in the raw free presheaf to `M.map f.op m`. The ordinary free abelian group
universal property extends this assignment uniquely to a homomorphism on each
value. For `a : V ⟶ U`, functoriality identifies restriction of that image
with `M.map (a ≫ f).op m`; equality on generators therefore proves naturality.
The universal property of sheafification extends this presheaf morphism
uniquely to `Z[Y] ⟶ M`. Its value at the identity bracket is `m`, proving
surjectivity. Conversely, the naturality of any sheaf morphism and of the
sheafification unit forces the image of `[f]` to be restriction along `f` of
its identity-generator value. Two morphisms with the same such value agree
on every raw free generator, hence on the free presheaf. Uniqueness of the
sheafification extension makes them equal, proving injectivity. The `ULift`
of the generators is removed by its canonical bijection with continuous maps.
The argument applies to empty spaces as well: the empty-cover sheaf condition
forces `M(∅)` to be the zero group, and no injectivity of the unit is used.
-/
theorem freeCondensedEvaluation_bijective {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ)
    (M : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}) :
    Function.Bijective (freeCondensedEvaluation hκ Y M) := by
  let : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  let e := ((sheafificationAdjunction (generatedTopology κ hκ.1.le)
    AddCommGrpCat).homEquiv (freePresheaf Y) M).trans
      (((AddCommGrpCat.adj.whiskerRight (TestSpaceCategory κ)ᵒᵖ).homEquiv
        (uliftYoneda.{u+1}.obj Y) M.obj).trans uliftYonedaEquiv)
  change Function.Bijective (fun g ↦ e g)
  exact e.bijective

/-- A morphism sends each bracket to restriction of its identity-generator value.

Source: the generator calculation with `F_Y` on p. 66 and Definition 10.4 on
p. 67 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Restriction of the raw generator of `id_Y` along `f : U ⟶ Y` is the
generator of `f`, since restriction in the representable presheaf is
precomposition. Naturality of the sheafification unit gives the same identity
for their brackets in `Z[Y]`. Apply naturality of `g` to this restriction
identity. Its left side is the displayed value of `g` on `[f]`, and its right
side is restriction of `g` on `[id_Y]`, as required. This only uses naturality
of the unit, so no injectivity of the unit or nonemptiness of `U` is needed.
-/
theorem freeCondensedEvaluation_app {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ)
    (M : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
    (g : freeCondensedAbelian hκ Y ⟶ M) (U : TestSpaceCategory κ) (f : U ⟶ Y) :
    g.hom.app (op U) (freeCondensedBracket hκ Y U f) =
      M.obj.map f.op (freeCondensedEvaluation hκ Y M g) := by
  let : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  let η := toSheafify (generatedTopology κ hκ.1.le) (freePresheaf Y) ≫ g.hom
  have hn := ConcreteCategory.congr_hom (η.naturality f.op)
    (FreeAbelianGroup.of (ULift.up (𝟙 Y)))
  change η.app (op U)
      ((freePresheaf Y).map f.op (FreeAbelianGroup.of (ULift.up (𝟙 Y)))) =
    M.obj.map f.op (η.app (op Y) (FreeAbelianGroup.of (ULift.up (𝟙 Y)))) at hn
  have hf : (freePresheaf Y).map f.op (FreeAbelianGroup.of (ULift.up (𝟙 Y))) =
      FreeAbelianGroup.of (ULift.up f) := by
    change FreeAbelianGroup.map
      (fun x : ULift.{u+1} (Y ⟶ Y) ↦ ULift.up (f ≫ x.down))
      (FreeAbelianGroup.of (ULift.up (𝟙 Y))) = FreeAbelianGroup.of (ULift.up f)
    simp only [FreeAbelianGroup.map_of_apply, Category.comp_id]
  rw [hf] at hn
  exact hn

/-- The free-object universal property packaged as an equivalence.

Source: the paragraph after Definition 10.4, p. 67 of
`literature/nonfree_tree_algebra_lecture.pdf`. The forward map is explicit;
the inverse is obtained from the named bijectivity proof.
-/
noncomputable def freeCondensedHomEquiv {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ)
    (M : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}) :
    (freeCondensedAbelian hκ Y ⟶ M) ≃ M.obj.obj (op Y) :=
  Equiv.ofBijective (freeCondensedEvaluation hκ Y M)
    (freeCondensedEvaluation_bijective hκ Y M)

/-- The equivalence is evaluation on `[id_Y]`, as in the calculation with
`F_Y`, pp. 66--67 of `literature/nonfree_tree_algebra_lecture.pdf`.
Proof: this is the defining forward map of `Equiv.ofBijective`.
-/
@[simp] theorem freeCondensedHomEquiv_apply {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ)
    (M : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
    (g : freeCondensedAbelian hκ Y ⟶ M) :
    freeCondensedHomEquiv hκ Y M g =
      g.hom.app (op Y) (freeCondensedBracket hκ Y Y (𝟙 Y)) := rfl

/-- A section corresponds to the morphism sending `[f]` to `f* m`.

Source: the calculation with `F_Y`, pp. 66--67 of
`literature/nonfree_tree_algebra_lecture.pdf`.
Proof: apply `freeCondensedEvaluation_app` to the inverse image of `m` and
use the inverse law of the representing equivalence.
-/
@[simp] theorem freeCondensedHomEquiv_symm_app {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ)
    (M : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
    (m : M.obj.obj (op Y)) (U : TestSpaceCategory κ) (f : U ⟶ Y) :
    ((freeCondensedHomEquiv hκ Y M).symm m).hom.app (op U)
        (freeCondensedBracket hκ Y U f) = M.obj.map f.op m := by
  exact (freeCondensedEvaluation_app hκ Y M
    ((freeCondensedHomEquiv hκ Y M).symm m) U f).trans
      (congrArg (M.obj.map f.op) ((freeCondensedHomEquiv hκ Y M).apply_symm_apply m))

/-- The representing equivalence is natural in the receiving sheaf.

Source: the universal property after Definition 10.4, p. 67 of
`literature/nonfree_tree_algebra_lecture.pdf`.
Proof: evaluation of the composite at `[id_Y]` is the component of the
second morphism applied to evaluation of the first at `[id_Y]`.
-/
@[simp] theorem freeCondensedHomEquiv_naturality_right {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (Y : TestSpaceCategory κ)
    {M N : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}}
    (g : freeCondensedAbelian hκ Y ⟶ M) (φ : M ⟶ N) :
    freeCondensedHomEquiv hκ Y N (g ≫ φ) =
      φ.hom.app (op Y) (freeCondensedHomEquiv hκ Y M g) := rfl

/-- The representing equivalence is contravariantly natural in the test space.

Source: the functoriality and universal property in Definition 10.4 and the
following paragraph, p. 67 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The raw presheaf map induced by `f : Y ⟶ Y'` sends the generator of
`id_Y` to the generator of `f`. Naturality of the sheafification unit with
respect to this raw map therefore gives `Z[f]([id_Y]) = [f]`. Evaluate the
composite `Z[f] ≫ g` on `[id_Y]` and use this identity. Its value is `g([f])`.
The formula `freeCondensedEvaluation_app` identifies the latter with
restriction along `f` of the value of `g` on `[id_Y']`. The forward map of
`freeCondensedHomEquiv` is exactly identity-generator evaluation, giving the
claimed equality, for every test-space map including maps with empty domain.
-/
@[simp] theorem freeCondensedHomEquiv_naturality_left {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) {Y Y' : TestSpaceCategory κ}
    (f : Y ⟶ Y')
    (M : Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1})
    (g : freeCondensedAbelian hκ Y' ⟶ M) :
    freeCondensedHomEquiv hκ Y M (freeCondensedMap hκ f ≫ g) =
      M.obj.map f.op (freeCondensedHomEquiv hκ Y' M g) := by
  let : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
    hasSheafifyAddCommGrp hκ
  have hb : (freeCondensedMap hκ f).hom.app (op Y)
      (freeCondensedBracket hκ Y Y (𝟙 Y)) = freeCondensedBracket hκ Y' Y f := by
    have hn := congrArg
      (fun η ↦ η.app (op Y) (FreeAbelianGroup.of (ULift.up (𝟙 Y))))
      (toSheafify_naturality (generatedTopology κ hκ.1.le)
        ((freePresheafFunctor (κ := κ)).map f))
    change (toSheafify (generatedTopology κ hκ.1.le) (freePresheaf Y')).app (op Y)
        (((freePresheafFunctor (κ := κ)).map f).app (op Y)
          (FreeAbelianGroup.of (ULift.up (𝟙 Y)))) = _ at hn
    have hf : ((freePresheafFunctor (κ := κ)).map f).app (op Y)
        (FreeAbelianGroup.of (ULift.up (𝟙 Y))) = FreeAbelianGroup.of (ULift.up f) := by
      change FreeAbelianGroup.map
        (fun x : ULift.{u+1} (Y ⟶ Y) ↦ ULift.up (x.down ≫ f))
        (FreeAbelianGroup.of (ULift.up (𝟙 Y))) = FreeAbelianGroup.of (ULift.up f)
      simp only [FreeAbelianGroup.map_of_apply, Category.id_comp]
    rw [hf] at hn
    exact hn.symm
  change g.hom.app (op Y)
    ((freeCondensedMap hκ f).hom.app (op Y) (freeCondensedBracket hκ Y Y (𝟙 Y))) = _
  rw [hb]
  exact freeCondensedEvaluation_app hκ Y' M g Y f

end Paper
