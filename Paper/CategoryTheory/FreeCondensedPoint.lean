import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Category.Grp.Adjunctions
import Paper.CategoryTheory.FreeCondensed
import Paper.Topology.PointMaps
import Paper.CategoryTheory.LocalSheafification

/-!
# The free condensed abelian group evaluated at the point

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.11(i), p. 69,
with proof on p. 70.

The canonical homomorphism from the ordinary free abelian group on the points of `Y`
sends the generator `y` to the bracket of the constant map `∗ → Y`. The lemma says
that this homomorphism is bijective, identifying the actual sheaf value `Z[Y](∗)`
with the ordinary free abelian group and fixing the identification on generators.
All test spaces remain at the same fixed cardinal bound `κ`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

variable {κ : Cardinal.{u}}

/-- The canonical homomorphism sending the ordinary free generator `y` to `[y]`
in the sheaf value `Z[Y](∗)`.

Source: Lemma 10.11(i), pp. 69–70 of `literature/nonfree_tree_algebra_lecture.pdf`.
The bracket is the image under the sheafification unit of the generator for the
constant point map. Mathlib's `FreeAbelianGroup.lift` extends this concrete
assignment to an additive homomorphism. Its domain uses the actual points of `Y`,
without an auxiliary universe lift of those points.
-/
noncomputable def freeCondensedPointLift (hκ : IsUncountableStrongLimit κ)
    (Y : TestSpaceCategory κ) :
    FreeAbelianGroup Y.obj →+
      (freeCondensedAbelian hκ Y).obj.obj (op (pointTestSpace hκ)) :=
  FreeAbelianGroup.lift
    (fun y ↦ freeCondensedBracket hκ Y (pointTestSpace hκ) (testSpacePointMap hκ Y y))

/-- Lemma 10.11(i): the canonical generator map bijects the ordinary free abelian
group on `Y` with the value `Z[Y](∗)` of the sheafified free object.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 10.11(i), p. 69,
and its proof on p. 70.

Proof: Write `F_Y` for the raw free abelian presheaf and `η : F_Y → Z[Y]` for
the sheafification unit. We first show that its component at `∗` is bijective.
For any section `s` of `Z[Y](∗)`, local existence for sheafification gives a
finite jointly surjective cover `q_j : U_j → ∗` on which `s` has representatives
`a_j` in `F_Y(U_j)`. Since the target has a point, some `U_j` has a point `x`.
The constant map `e : ∗ → U_j` at `x` satisfies `q_j ∘ e = id`. Pulling `a_j`
back along `e`, naturality of `η` and functoriality show that its image is `s`.
This proves surjectivity. If `a,b` in `F_Y(∗)` have the same image, local equality
for sheafification gives a cover on which their restrictions agree. Choose a
point in a nonempty member and pull this equality back along its section from
`∗`. The same identity `q_j ∘ e = id` gives `a = b`, proving injectivity.

Finally `F_Y(∗)` is the ordinary free abelian group on the continuous maps
`∗ → Y`, with the canonical `ULift` of generators used by `freePresheaf`.
The point-map equivalence identifies these generators with the actual points
of `Y`; removing the auxiliary lift does not change the free group. Composing
this generator-preserving group isomorphism with the bijective component of
`η` is precisely `freeCondensedPointLift`, by its values on generators and
the free abelian group's universal property. Thus that homomorphism is
bijective. This also treats empty `Y`: both groups are zero, and no point of
`Y` was chosen anywhere in the argument.
-/
theorem freeCondensedPointLift_bijective (hκ : IsUncountableStrongLimit κ)
    (Y : TestSpaceCategory κ) :
    Function.Bijective (freeCondensedPointLift hκ Y) := by
  have cover_point : ∀ (X : TestSpaceCategory κ) (T : Sieve X),
      T ∈ generatedTopology κ hκ.1.le X →
      ∀ x : X.obj, ∃ e : pointTestSpace hκ ⟶ X, T e ∧ e.hom PUnit.unit = x := by
    have hcover_point : ∀ (X : TestSpaceCategory κ) (T : Sieve X),
        Coverage.Saturate (coveringCoverage κ hκ.1.le) X T →
        ∀ x : X.obj, ∃ e : pointTestSpace hκ ⟶ X, T e ∧ e.hom PUnit.unit = x := by
      intro X T hT
      induction hT with
      | of X R hR =>
          intro x
          dsimp [coveringCoverage] at hR
          rcases hR with ⟨J, hJ, Uj, q, hq, rfl⟩
          rcases hq x with ⟨j, y, hy⟩
          let e₀ : pointTestSpace hκ ⟶ Uj j := testSpacePointMap hκ (Uj j) y
          let e : pointTestSpace hκ ⟶ X := e₀ ≫ q j
          refine ⟨e, ?_, ?_⟩
          · exact (Sieve.ofArrows Uj q).downward_closed
              (Sieve.ofArrows_mk Uj q j) e₀
          · change (q j).hom (e₀.hom PUnit.unit) = x
            rw [show e₀.hom PUnit.unit = y from rfl, hy]
      | top X =>
          intro x
          let e : pointTestSpace hκ ⟶ X := testSpacePointMap hκ X x
          exact ⟨e, trivial, rfl⟩
      | transitive X R T hR hRT ihR ihT =>
          intro x
          obtain ⟨f, hf, hy⟩ := ihR x
          obtain ⟨g, hg, hgy⟩ := ihT hf PUnit.unit
          refine ⟨g ≫ f, ?_, ?_⟩
          · exact hg
          · change f.hom (g.hom PUnit.unit) = x
            rw [hgy, hy]
    intro X T hT x
    change T ∈ (coveringCoverage κ hκ.1.le).toGrothendieck _ at hT
    rw [Coverage.mem_toGrothendieck] at hT
    exact hcover_point X T hT x

  have point_end (e : pointTestSpace hκ ⟶ pointTestSpace hκ) : e = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    ext z
    cases e.hom z
    rfl

  let F := freePresheaf (κ := κ) Y
  let η : F.obj (op (pointTestSpace hκ)) ⟶
      (freeCondensedAbelian hκ Y).obj.obj (op (pointTestSpace hκ)) := by
    letI : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
      hasSheafifyAddCommGrp hκ
    exact (toSheafify (generatedTopology κ hκ.1.le) (freePresheaf (κ := κ) Y)).app
      (op (pointTestSpace hκ))

  have η_bijective : Function.Bijective η := by
    letI : HasSheafify (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1} :=
      hasSheafifyAddCommGrp hκ
    constructor
    · intro a b hab
      have hloc :=
        (Paper.CategoryTheory.localSheafification (generatedTopology κ hκ.1.le) F).2
          _ a b hab
      obtain ⟨e, he, _⟩ := cover_point (pointTestSpace hκ)
        (Presheaf.equalizerSieve a b) hloc PUnit.unit
      have heid : e = 𝟙 (pointTestSpace hκ) := point_end e
      have heq : F.map e.op a = F.map e.op b := he
      simpa [heid] using heq
    · intro s
      have hloc :=
        (Paper.CategoryTheory.localSheafification (generatedTopology κ hκ.1.le) F).1
          _ s
      obtain ⟨e, he, _⟩ := cover_point (pointTestSpace hκ)
        (Presheaf.imageSieve (toSheafify (generatedTopology κ hκ.1.le) F) s) hloc PUnit.unit
      have heid : e = 𝟙 (pointTestSpace hκ) := point_end e
      rcases he with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      change (toSheafify (generatedTopology κ hκ.1.le) F).app _ t = s
      rw [heid] at ht
      rw [op_id] at ht
      have hmap := (sheafify (generatedTopology κ hκ.1.le) F).map_id
        (op (pointTestSpace hκ))
      rw [hmap] at ht
      exact ht

  let pointToRaw : FreeAbelianGroup Y.obj →+
      ((freePresheaf (κ := κ) Y).obj (op (pointTestSpace hκ)) : Type (u + 1)) := by
    change FreeAbelianGroup Y.obj →+
      FreeAbelianGroup ((uliftYoneda.{u + 1, u, u + 1}.obj Y).obj
        (op (pointTestSpace hκ)))
    exact FreeAbelianGroup.lift
      (fun y ↦ FreeAbelianGroup.of
        ((ULift.up (testSpacePointMap hκ Y y) : ULift.{u + 1, u}
          (pointTestSpace hκ ⟶ Y))))

  have pointToRaw_bijective : Function.Bijective pointToRaw := by
    let e : Y.obj ≃ ULift.{u + 1, u} (pointTestSpace hκ ⟶ Y) :=
      { toFun := fun y ↦ ULift.up (testSpacePointMap hκ Y y)
        invFun := fun f ↦ pointMapEquiv hκ Y f.down
        left_inv := fun y ↦ rfl
        right_inv := fun f ↦ by
          apply ULift.ext
          exact (pointMap_bijective hκ Y).1 rfl
        }
    have he : Function.Bijective (FreeAbelianGroup.map e) := by
      exact (FreeAbelianGroup.equivOfEquiv e).bijective
    unfold pointToRaw
    change Function.Bijective (FreeAbelianGroup.lift (β := FreeAbelianGroup
        ((uliftYoneda.{u + 1, u, u + 1}.obj Y).obj (op (pointTestSpace hκ))))
        (fun y : Y.obj ↦ FreeAbelianGroup.of
          ((ULift.up (testSpacePointMap hκ Y y) : ULift.{u + 1, u}
            (pointTestSpace hκ ⟶ Y)))) )
    have heq : FreeAbelianGroup.map e =
        FreeAbelianGroup.lift (β := FreeAbelianGroup
          ((uliftYoneda.{u + 1, u, u + 1}.obj Y).obj (op (pointTestSpace hκ))))
          (fun y : Y.obj ↦ FreeAbelianGroup.of
            ((ULift.up (testSpacePointMap hκ Y y) : ULift.{u + 1, u}
              (pointTestSpace hκ ⟶ Y)))) := by
      apply FreeAbelianGroup.lift_ext
      intro y
      rfl
    rw [← heq]
    exact he

  have lift_eq : freeCondensedPointLift hκ Y = η.hom.comp pointToRaw := by
    apply FreeAbelianGroup.lift_ext
    intro y
    dsimp [pointToRaw]
    change (freeCondensedPointLift hκ Y) (FreeAbelianGroup.of y) =
      η.hom
        ((FreeAbelianGroup.lift (β := FreeAbelianGroup
          ((uliftYoneda.{u + 1, u, u + 1}.obj Y).obj (op (pointTestSpace hκ))))
          (fun y : Y.obj ↦ FreeAbelianGroup.of
            ((ULift.up (testSpacePointMap hκ Y y) : ULift.{u + 1, u}
              (pointTestSpace hκ ⟶ Y)))) (FreeAbelianGroup.of y)))
    rw [FreeAbelianGroup.lift_apply_of]
    simp only [freeCondensedPointLift, FreeAbelianGroup.lift_apply_of]
    rfl

  rw [lift_eq]
  have hη : Function.Bijective η.hom := by
    exact η_bijective
  constructor
  · intro a b hab
    apply pointToRaw_bijective.1
    apply hη.1
    exact hab
  · intro s
    obtain ⟨r, hr⟩ := hη.2 s
    obtain ⟨a, ha⟩ := pointToRaw_bijective.2 r
    exact ⟨a, by simpa [AddMonoidHom.comp_apply] using
      (congrArg (fun z ↦ η.hom z) ha).trans hr⟩


/-- The additive identification `FreeAbelianGroup Y ≃+ Z[Y](∗)` of Lemma 10.11(i),
pp. 69–70 of `literature/nonfree_tree_algebra_lecture.pdf`.

Its forward map is the specified generator homomorphism `freeCondensedPointLift`.
Its inverse is obtained from the named bijectivity theorem; only that theorem's
proof is postponed. In particular the image of `FreeAbelianGroup.of y` is the
bracket for `testSpacePointMap hκ Y y`, as prescribed by the paper's notation `[y]`.
-/
noncomputable def freeCondensedPointEquiv (hκ : IsUncountableStrongLimit κ)
    (Y : TestSpaceCategory κ) :
    FreeAbelianGroup Y.obj ≃+
      (freeCondensedAbelian hκ Y).obj.obj (op (pointTestSpace hκ)) :=
  AddEquiv.ofBijective (freeCondensedPointLift hκ Y)
    (freeCondensedPointLift_bijective hκ Y)

end Paper

