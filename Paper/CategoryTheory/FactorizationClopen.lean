import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Sites.Limits
import Paper.CategoryTheory.FiniteBranchExtraction
import Paper.CategoryTheory.FreeMapBracket
import Paper.Topology.RetractClopenObstruction

/-!
# A clopen surjection from a finite split factorization

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Theorem 10.14,
Step 2, printed p. 71, and the split-kernel paragraph on printed p. 70.

The statement uses the bounded test site at the original cardinal `κ`. The
finite power of the split kernel is Mathlib's biproduct indexed by `Fin m`.
The conclusion uses the same subspace topologies and section image as
Definition 10.13. Neither density nor the clopen obstruction is assumed.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace Paper

-- Sheaves of abelian groups have finite products and are preadditive. This
-- supplies their finite biproducts without adding an existence hypothesis.
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- A finite split factorization through copies of the kernel of `Z[r]`
produces nonempty clopens off the section image with a continuous surjection.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Theorem 10.14,
Step 2, printed p. 71. The kernel projection comes from the split-kernel
paragraph on printed p. 70. The hypotheses are only the retraction identity,
nonempty extremally disconnected test spaces, and the displayed factorization.

Proof: Write `F = Z[r]`, `I = Z[i]`, and `j : P → Z[S]` for the kernel
inclusion. Functoriality gives `I ≫ F = id`. The kernel property factors
`id - F ≫ I` as `π ≫ j` for `π : Z[S] → P`. Composing this equality with
`j` and cancelling the monic `j` gives `j ≫ π = id`; composing with `I`
and cancelling `j` gives `I ≫ π = 0`. In particular, `π` kills every point
generator in the section image `R = range i`.

For each `k : Fin m`, put `a_k = a ≫ p_k`, `b_k = ι_k ≫ b`,
`α_k = a_k ≫ j`, and `β_k = π ≫ b_k`. The finite biproduct total identity,
`j ≫ π = id`, and `a ≫ b = id` give `∑ k, α_k ≫ β_k = id`. Each `β_k`
kills the generators in `R`. Lemma 10.11(ii), applied to these finitely many
maps, supplies finitely many incoming branches `f : U → S`, with clopen
`U ⊆ T`, and outgoing branches `g : W → T`, with clopen `W ⊆ S`. Each
branch retains its intermediate copy label `k`. Lemma 10.11(i) identifies
point evaluations with ordinary free abelian groups, and (ii) supplies the
pointwise branch formulas.

Fix `t ∈ T`. In each copy combine all equal values in `α_k[t]`, writing
the result as `∑ s, c_(k,s)[s]` with finite support. If `d_(k,s,t)` is the
coefficient of `[t]` in `β_k[s]`, taking this coefficient in the identity
above gives `∑ k,s, c_(k,s) d_(k,s,t) = 1`. The terms with `s ∈ R` vanish.
Thus some `k` and `s ∉ R` have both coefficients nonzero. The first nonzero
coefficient requires an incoming branch with `f(t) = s`; the second requires
an outgoing branch in the same copy with `g(s) = t`. This argument combines
coefficients before choosing branches, so it permits cancellation between
branches with equal values.

For each incoming/outgoing pair in a common copy, let `A_(f,g)` consist of
the points `t ∈ U` with `f(t) ∈ W ∖ R` and `g(f(t)) = t`. There are finitely
many such pairs and their sets cover `T`. The image `R` is closed, being the
continuous image of compact `T` into Hausdorff `S`. The composition domain
`D = {t ∈ U | f(t) ∈ W}` is clopen in `U`, hence clopen in `T`. The equalizer
of `g ∘ f` and the inclusion into `T` is closed in `D`, hence closed in `T`.
The condition `f(t) ∉ R` is open in `U`, hence open in `T`. Therefore each
`A_(f,g)` is the intersection of an open and a closed subset of `T`, so is
locally closed in the ambient space.

By Lemma 10.7's finite locally closed cover assertion, one `A_(f,g)` has
nonempty interior. The clopen basis of `T` supplies a nonempty clopen `V`
contained in that interior. Consequently `f(V) ⊆ W ∖ R`, and `g(f(v)) = v`
for all `v ∈ V`. The set `f(V)` is compact. Cover it by clopen neighborhoods
contained in the open set `W ∖ R` and choose a finite subcover. Their union
is a clopen `C₀` of `S` with `f(V) ⊆ C₀ ⊆ W ∖ R`. The preimage of `V`
under `g : W → T` is clopen in `W`, hence clopen in `S` since `W` is clopen.
Intersecting this ambient clopen with `C₀` gives a clopen `C` disjoint from
`R`. Restricting `g` and its codomain gives a continuous map `q : C → V`.
For every `v ∈ V`, the point `f(v)` belongs to `C` and maps to `v`, so `q`
is surjective. Since `V` is nonempty this also makes `C` nonempty.

For `m = 0`, the coefficient identity would read `0 = 1`, so the premise
is impossible. If the section is surjective, every `β_k` is zero and the
same contradiction applies. Nonemptiness of `T` is essential to the stated
conclusion; no density or obstruction hypothesis enters the argument.
-/
theorem exists_clopen_surjection_of_split_kernel_factorization
    {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)
    (S T : TestSpaceCategory κ)
    [Nonempty S.obj] [Nonempty T.obj]
    [ExtremallyDisconnected S.obj] [ExtremallyDisconnected T.obj]
    (i : T ⟶ S) (r : S ⟶ T) (hir : i ≫ r = 𝟙 T)
    (m : ℕ)
    (a : freeCondensedAbelian hκ T ⟶
      biproduct (fun _ : Fin m ↦ kernel (freeCondensedMap hκ r)))
    (b : biproduct (fun _ : Fin m ↦ kernel (freeCondensedMap hκ r)) ⟶
      freeCondensedAbelian hκ T)
    (hab : a ≫ b = 𝟙 (freeCondensedAbelian hκ T)) :
    ∃ (C : Set S.obj) (V : Set T.obj),
      IsClopen C ∧ C.Nonempty ∧ IsClopen V ∧ V.Nonempty ∧
        Disjoint C (Set.range i.hom) ∧
          ∃ q : C(C, V), Function.Surjective q := by
  classical
  let F := freeCondensedMap hκ r
  let I := freeCondensedMap hκ i
  let P := kernel F
  let j : P ⟶ freeCondensedAbelian hκ S := kernel.ι F
  have hIF : I ≫ F = 𝟙 (freeCondensedAbelian hκ T) := by
    simpa only [freeCondensedMap_comp, freeCondensedMap_id] using
      congrArg (freeCondensedMap hκ) hir
  let π : freeCondensedAbelian hκ S ⟶ P :=
    kernel.lift F (𝟙 _ - F ≫ I) (by
      simp [Preadditive.sub_comp, Category.assoc, hIF])
  have hπj : π ≫ j = 𝟙 _ - F ≫ I := kernel.lift_ι F _ _
  have hjπ : j ≫ π = 𝟙 P := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hπj]
    simp [Preadditive.comp_sub, ← Category.assoc, j, kernel.condition]
  have hIπ : I ≫ π = 0 := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hπj]
    simp [Preadditive.comp_sub, ← Category.assoc, hIF]
  let α : Fin m → (freeCondensedAbelian hκ T ⟶ freeCondensedAbelian hκ S) :=
    fun k ↦ a ≫ biproduct.π (fun _ : Fin m ↦ P) k ≫ j
  let β : Fin m → (freeCondensedAbelian hκ S ⟶ freeCondensedAbelian hκ T) :=
    fun k ↦ π ≫ biproduct.ι (fun _ : Fin m ↦ P) k ≫ b
  have hidentity : ∑ k, α k ≫ β k = 𝟙 (freeCondensedAbelian hκ T) := by
    calc
      ∑ k, α k ≫ β k =
          ∑ k, a ≫ (biproduct.π (fun _ : Fin m ↦ P) k ≫
            biproduct.ι (fun _ : Fin m ↦ P) k) ≫ b := by
        apply Finset.sum_congr rfl
        intro k _
        calc
          α k ≫ β k = (a ≫ biproduct.π (fun _ : Fin m ↦ P) k) ≫
              (j ≫ π) ≫ (biproduct.ι (fun _ : Fin m ↦ P) k ≫ b) := by
            simp only [α, β, Category.assoc]
          _ = _ := by rw [hjπ]; simp only [Category.id_comp, Category.assoc]
      _ = a ≫ (∑ k, biproduct.π (fun _ : Fin m ↦ P) k ≫
          biproduct.ι (fun _ : Fin m ↦ P) k) ≫ b := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 _ := by
        rw [biproduct.total]
        dsimp only [P, F]
        simpa only [Category.id_comp] using hab
  have hIβ : ∀ k, I ≫ β k = 0 := by
    intro k
    dsimp only [β]
    rw [← Category.assoc, ← Category.assoc, hIπ]
    simp
  have hi : Continuous i.hom := by fun_prop
  apply exists_clopen_surjection_of_finite_identity_decomposition hκ S T
    (Set.range i.hom) hi.isClosedMap.isClosed_range m α β hidentity
  intro k s hs
  obtain ⟨t, rfl⟩ := hs
  have hpoint : testSpacePointMap hκ T t ≫ i =
      testSpacePointMap hκ S (i.hom t) := (pointMap_bijective hκ S).1 rfl
  have hb := congrArg (fun φ ↦ φ.hom.app (Opposite.op (pointTestSpace hκ))
    (freeCondensedBracket hκ T (pointTestSpace hκ) (testSpacePointMap hκ T t))) (hIβ k)
  change (β k).hom.app (Opposite.op (pointTestSpace hκ))
      ((freeCondensedMap hκ i).hom.app (Opposite.op (pointTestSpace hκ))
        (freeCondensedBracket hκ T (pointTestSpace hκ) (testSpacePointMap hκ T t))) = 0 at hb
  rw [freeCondensedMap_bracket, hpoint] at hb
  exact hb

end Paper
