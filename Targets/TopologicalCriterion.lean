import Mathlib.CategoryTheory.Presentable.Retracts
import Paper.CategoryTheory.FreeCompactProjective
import Paper.CategoryTheory.FreeKernelFactorization
import Paper.CategoryTheory.FactorizationClopen
import Paper.CategoryTheory.FreeCondensedFiniteCoproducts
import Paper.CategoryTheory.SplitKernel

/-!
# The topological criterion for a nonfree compact projective

Source: Theorem 10.14 and its proof, pp. 70–71 of
`literature/nonfree_tree_algebra_lecture.pdf`.

All free objects, the kernel, and all isomorphisms belong to the sheaf category at the
same fixed uncountable strong-limit bound `κ`. The spaces are objects of
`TestSpaceCategory κ`, which includes the strict size bound. Their additional
extremal-disconnectedness assumptions permit using `RetractClopenObstruction` on
the same underlying spaces, bundled as `Stonean` spaces.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace Paper

/-- The split kernel of a retraction satisfying Definition 10.13 is nonzero, compact,
projective, and is not free on any extremally disconnected test space at the same bound.

Source: Theorem 10.14, pp. 70–71 of `literature/nonfree_tree_algebra_lecture.pdf`,
including the split-kernel paragraph immediately before the theorem on p. 70.

Compactness is `IsFinitelyPresentable.{u+1}`: preservation of filtered colimits indexed
by small categories in the universe of the coefficient groups and sheaf morphisms.
This is the filtered-colimit definition of compactness in Definition 10.5. The
coefficient-universe lift is exactly the one in `freeCondensedAbelian`; the bound on
test spaces remains `κ`. Nonzeroness is categorical nonzeroness, `¬ IsZero P`.
The displayed equations specify a projection onto the actual kernel inclusion, and
therefore explicitly exhibit the direct summand asserted in the proof. The final
quantifier includes the empty extremally disconnected test space.

Proof:
Put `f = Z[r]`, `s = Z[i]`, and let `j` be the kernel inclusion. The section identity
and functoriality give `s ≫ f = 𝟙`. Since `(𝟙 - f ≫ s) ≫ f = 0`, the universal property
of the kernel supplies `π` with `π ≫ j = 𝟙 - f ≫ s`. Composing with `j`, using `j ≫ f = 0`,
and cancelling the monomorphism `j` gives `j ≫ π = 𝟙`. Hence `P` is a retract of `Z[S]`.
Proposition 10.9 makes `Z[S]` compact and projective because `S` is extremally
disconnected. These properties pass to `P`: lift maps from `P` after precomposing
with `π` and then precompose the lift with `j`; for compactness the comparison map
for `Hom(P, -)` is a retract of the bijective comparison for `Hom(Z[S], -)`.

The complement of `i(T)` is dense in nonempty `S`, hence contains a point `x`.
At the one-point test space, Lemma 10.11(i) identifies `Z[S]` with the ordinary free
abelian group on `S`. The identity for `π ≫ j` sends `[x]` to `[x] - [i(r(x))]`.
Its coefficient at `x` is one, because `x` is outside the section image. Thus this
element is nonzero, whereas it would vanish if `P` were a zero object.

Suppose `P` is isomorphic to `Z[X]` for an extremally disconnected test space `X`
at the same bound, and invert the isomorphism to obtain `φ : Z[X] ≅ P`. Step 1 of
the paper's proof, recorded in `paper-10.14-free-factorization`, gives a finite
split factorization of the identity of `Z[T]` through a finite power of `P`.
Indeed, apply Lemma 10.11(ii) to `jφ`. The coefficient-one calculation above forces
some branch to hit every point outside `i(T)`. The finitely many compact branch
images are closed, so density forces their union to be all of `S`. Their disjoint
union surjects onto `S`, and Lemma 10.8 supplies a section. Every branch domain is
clopen in `X`, so its free object is a summand of `Z[X]`. The disjoint-union formula
and the successive retractions therefore exhibit `Z[T]` as a summand of `P^⊕m`
for some natural number `m`. The finite union remains below the original bound `κ`.

Step 2, recorded in `paper-10.14-factorization-clopen`, extracts nonempty clopens
`C` in `S` and `V` in `T`, with `C` disjoint from `i(T)`, and a continuous surjection
`C → V`. To see this, compose the finite split factorization with the component
kernel inclusions and projections. The identity on `Z[T]` then factors through
finitely many copies of `Z[S]`, with every outgoing component zero on `i(T)`.
Represent all components by finitely many branches using Lemma 10.11. At each
`t`, the coefficient of `[t]` in the composite is one; after combining repeated
intermediate values in each copy, a nonzero contribution must pass through some
point outside `i(T)`. Thus some pair of incoming and outgoing branches in the
same copy takes `t` to such a point and back to `t`. The working sets of the
finitely many pairs are locally closed and cover `T`. Lemma 10.7 gives one pair
working on a nonempty clopen `V`. Its incoming image is compact and lies in the
outgoing branch domain off `i(T)`; the clopen basis and a finite subcover give a
clopen neighborhood `C₀` still inside that open set. Intersect `C₀` with the
outgoing inverse image of `V` to obtain `C`. The incoming branch on `V` is a
section of the outgoing restriction `C → V`, so this restriction is surjective.
This contradicts the clopen obstruction field of Definition 10.13, proving the
nonexistence of the assumed isomorphism.
-/
theorem topologicalCriterion {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (S T : TestSpaceCategory κ)
    [ExtremallyDisconnected S.obj] [ExtremallyDisconnected T.obj]
    (i : T ⟶ S) (r : S ⟶ T)
    (h : RetractClopenObstruction
      (S := Stonean.of S.obj) (T := Stonean.of T.obj)
      (ConcreteCategory.hom (C := CompHaus) i.hom)
      (ConcreteCategory.hom (C := CompHaus) r.hom)) :
    let f := freeCondensedMap hκ r
    let P := kernel f
    ¬ IsZero P ∧ IsFinitelyPresentable.{u+1} P ∧ Projective P ∧
      (∃ π : freeCondensedAbelian hκ S ⟶ P,
        kernel.ι f ≫ π = 𝟙 P ∧
          π ≫ kernel.ι f =
            𝟙 (freeCondensedAbelian hκ S) - f ≫ freeCondensedMap hκ i) ∧
      ∀ X : TestSpaceCategory κ, ExtremallyDisconnected X.obj →
        ¬ Nonempty (P ≅ freeCondensedAbelian hκ X) := by
  classical
  let : Nonempty S.obj := h.source_nonempty
  let : Nonempty T.obj := h.target_nonempty
  have hri : i ≫ r = 𝟙 T := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    exact h.retract
  let f := freeCondensedMap hκ r
  let e : SplitEpi f :=
    ⟨freeCondensedMap hκ i, by rw [← freeCondensedMap_comp, hri, freeCondensedMap_id]⟩
  let π := splitKernelProjection f e
  let R : Retract (kernel f) (freeCondensedAbelian hκ S) :=
    ⟨kernel.ι f, π, kernel_ι_splitKernelProjection f e⟩
  obtain ⟨hcompact, hprojective⟩ := freeCondensedAbelian_compact_projective hκ S
  let : IsFinitelyPresentable.{u+1} (freeCondensedAbelian hκ S) := hcompact
  let : Projective (freeCondensedAbelian hκ S) := hprojective
  let : HasFiniteBiproducts
      (Sheaf (generatedTopology κ hκ.1.le) AddCommGrpCat.{u+1}) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have hnonfree : ∀ X : TestSpaceCategory κ, ExtremallyDisconnected X.obj →
      ¬ Nonempty (kernel f ≅ freeCondensedAbelian hκ X) := by
    intro X hX ⟨φ⟩
    let : ExtremallyDisconnected X.obj := hX
    obtain ⟨m, a, b, hab⟩ :=
      free_kernel_finite_split_factorization hκ S T X i r hri h.dense_compl φ.symm
    obtain ⟨C, V, hC, hCn, hV, hVn, hdisj, q, hq⟩ :=
      exists_clopen_surjection_of_split_kernel_factorization hκ S T i r hri m a b hab
    exact h.no_clopen_surjection C V hC hCn hV hVn hdisj q hq
  have hnonzero : ¬ IsZero (kernel f) := by
    intro hz
    -- Nonfreeness includes the empty test space, whose free object is zero.
    let Y : Empty → TestSpaceCategory κ := Empty.elim
    let E := testSpaceFiniteCoproduct hκ Y
    have : IsEmpty E.obj := by
      change IsEmpty (Σ j : ULift.{u} (Fin (Fintype.card Empty)),
        (Y (finiteCoproductIndexEquiv Empty j)).obj)
      exact ⟨fun x ↦ Fin.elim0 (Fin.cast Fintype.card_empty x.1.down)⟩
    have : ExtremallyDisconnected E.obj := inferInstance
    exact hnonfree E inferInstance ⟨hz.iso (freeCondensedFiniteCoproduct_isZero_of_isEmpty hκ Y)⟩
  let : Fact Cardinal.aleph0.{u+1}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨hnonzero, R.isCardinalPresentable Cardinal.aleph0.{u+1}, R.projective,
    ⟨π, kernel_ι_splitKernelProjection f e, splitKernelProjection_ι f e⟩, hnonfree⟩

end Paper
