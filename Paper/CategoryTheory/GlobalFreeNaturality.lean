import Paper.CategoryTheory.GlobalFreeBoundComparison
import Paper.CategoryTheory.GlobalFreeMapCommonBound

/-!
# Compatibility of the global free maps with every bounded representative

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.4,
Proposition 10.16 and the assembly paragraph of §10.5, pp. 67 and 73.
This is the proof obligation for the explicit descent data in `GlobalFreeData`.
It concerns the specified generator-normalized isomorphisms, not arbitrary
object isomorphisms selected from a nonempty type.
-/

universe u

open CategoryTheory

namespace Paper

set_option backward.isDefEq.respectTransparency false in
/-- The explicit global map agrees with the bounded free map at every bound.

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: First consider bounds `α < β` and an `α`-test space `T`. Compose the
raw extension unit on `Z_α[T]` with the bounded map
`freeCondensedExtensionComparison`. This is a raw arrow from the free
representative at `α` to the free representative at `β`. Call it `d_αβ(T)`.
By the adjunction hom-equivalence, its underlying map into restriction is
precisely the smaller free morphism corresponding to the identity bracket
of `T` in the larger free sheaf: the inverse `hR` used to define the
comparison cancels the `hR` in the raw unit. Thus, over any smaller test
space `U`, it sends `[g : U → T]` to the larger bracket `[g]`, by
`freeCondensedHomEquiv_symm_app`. Equality of maps into any restricted larger
sheaf can be checked on the identity bracket by injectivity of the smaller
free evaluation equivalence. Here restriction is a sheaf because it is
identified with the right adjoint by `globalBoundedRestrictionIso`.

These descriptions give two identities of raw arrows. For `α < β < γ`,
`d_αβ(T)` followed by `d_βγ(T)` equals `d_αγ(T)`: on the identity bracket,
both composites give `[id_T]` at `γ`. For a continuous map `a : T → T'`
between smaller test spaces, applying the smaller free map and then
`d_αβ(T')` equals applying `d_αβ(T)` and then the larger free map. Both
send the identity bracket to `[a]`, using `freeCondensedMap_bracket`.
The same identities with an unchanged bound use the ordinary bounded
identity and bounded free map. This proves transitivity and naturality
before localization, so the localization functor preserves both identities.

The image of `d_αβ(T)` is exactly the hom of `globalFreeEnlargeIso`: its
first factor is the localized raw unit and its second is the image of the
specified bounded comparison. Hence these images are invertible. Given
any finite collection of bounds, choose an uncountable strong-limit `ν`
strictly above all of them, by applying `exists_uncountableStrongLimit_gt`
to their finite maximum. Transitivity rewrites every two-bound comparison
as `d_αν(T)` followed by the inverse of `d_βν(T)`, regardless of the
intermediate common bound chosen in `globalFreeBoundComparison`. Indeed,
postcomposition with the invertible image of `d_μν(T)` identifies the
comparison through `μ` with this expression through `ν`, and cancellation
removes that image. Thus comparisons are independent of that auxiliary
common bound and satisfy the cocycle identity.

Apply this observation with a bound `ν` above `κ`, the chosen bounds of
`X.obj` and `Y.obj`, the common bound defining `globalFreeMap f.hom`, and
the two common bounds defining `globalFreeComparison hκ X` and its `Y`
counterpart. Rewrite all comparisons through `ν`. The defining expression
for the global map becomes `d_Xν ≫ Z_ν[f] ≫ d_Yν⁻¹`. Compose it with the
comparison from the chosen representative of `Y` to its `κ`-representative.
Cancel the inverse pair at `Y`; naturality of `d_κν` changes the remaining
bounded free map to `Z_κ[f]`. The result is the comparison at `X` followed
by `Z_κ[f]`, which is exactly the displayed equation. Empty spaces are
allowed throughout: free evaluation and the bracket formula already include
the empty-cover sheaf condition, and no step requires a nonzero generator.
-/
theorem globalFreeMap_comparison {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) {X Y : TestSpaceCategory κ} (f : X ⟶ Y) :
    globalFreeMap f.hom ≫ (globalFreeComparison hκ Y).hom =
      (globalFreeComparison hκ X).hom ≫ (globalFreeAtBound κ hκ).map f := by
  let α := globalFreeBound X.obj
  let β := globalFreeBound Y.obj
  let μ := globalFreeCommonBound α β
  let cX := globalFreeCommonBound α κ
  let cY := globalFreeCommonBound β κ
  obtain ⟨ν, hν, hN⟩ := exists_uncountableStrongLimit_gt (max μ (max cX cY))
  have hμ : μ < ν := lt_of_le_of_lt (le_max_left _ _) hN
  have hcX : cX < ν := lt_of_le_of_lt
    ((le_max_left cX cY).trans (le_max_right μ _)) hN
  have hcY : cY < ν := lt_of_le_of_lt
    ((le_max_right cX cY).trans (le_max_right μ _)) hN
  have hαν : α < ν := (globalFreeCommonBound_left α β).trans hμ
  have hβν : β < ν := (globalFreeCommonBound_right α β).trans hμ
  have hκν : κ < ν := (globalFreeCommonBound_right α κ).trans hcX
  let eX := globalFreeEnlargeIso (globalFreeBound_strongLimit X.obj) hν hαν
    (globalFreeBoundedSpace X.obj)
  let eY := globalFreeEnlargeIso (globalFreeBound_strongLimit Y.obj) hν hβν
    (globalFreeBoundedSpace Y.obj)
  have HX : (globalFreeComparison hκ X).hom ≫
      (globalFreeEnlargeIso hκ hν hκν X).hom = eX.hom :=
    globalFreeBoundComparison_to_common (globalFreeBound_strongLimit X.obj) hκ hν
      hcX X.obj (globalFreeBound_contains X.obj) X.property
  have HY : (globalFreeComparison hκ Y).hom ≫
      (globalFreeEnlargeIso hκ hν hκν Y).hom = eY.hom :=
    globalFreeBoundComparison_to_common (globalFreeBound_strongLimit Y.obj) hκ hν
      hcY Y.obj (globalFreeBound_contains Y.obj) Y.property
  apply (cancel_mono (globalFreeEnlargeIso hκ hν hκν Y).hom).mp
  calc
    (globalFreeMap f.hom ≫ (globalFreeComparison hκ Y).hom) ≫
        (globalFreeEnlargeIso hκ hν hκν Y).hom = globalFreeMap f.hom ≫ eY.hom := by
      rw [Category.assoc, HY]
    _ = eX.hom ≫ (globalFreeAtBound ν hν).map ((boundedSiteInclusion hκν.le).map f) :=
      globalFreeMap_to_common f.hom hν hμ
    _ = ((globalFreeComparison hκ X).hom ≫ (globalFreeAtBound κ hκ).map f) ≫
        (globalFreeEnlargeIso hκ hν hκν Y).hom := by
      rw [Category.assoc, globalFreeEnlargeIso_naturality hκ hν hκν f,
        ← Category.assoc, HX]

end Paper
