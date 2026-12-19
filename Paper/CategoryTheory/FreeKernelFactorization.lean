import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Separation.Hausdorff
import Paper.CategoryTheory.FreeCondensed
import Paper.Topology.RetractClopenObstruction

import Paper.CategoryTheory.FreeKernelBranchCover
import Paper.CategoryTheory.FreeCondensedFiniteCoproducts
import Paper.Topology.ClopenMapExtension

/-!
# Finite split factorization from a free split kernel

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Theorem 10.14,
Step 1, printed p. 71, and the split-kernel paragraph on p. 70.

All objects belong to the same fixed bounded test site. The hypotheses use only the
section identity and density from Definition 10.13(i); its clopen obstruction is not
assumed. Finite powers mean Mathlib's finite biproducts in the sheaf category with
the same auxiliary coefficient universe as `freeCondensedAbelian`.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace Paper

noncomputable section

-- Finite limits of sheaves and preadditivity supply the finite biproducts.
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {κ : Cardinal.{u}} (hκ : IsUncountableStrongLimit κ)

/-- A free split kernel makes `Z[T]` a retract of a finite biproduct of that kernel.

Source: proof of Theorem 10.14, Step 1, printed p. 71 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: put `P = ker Z[r]` and let `j : P → Z[S]` be the kernel inclusion. The section
identity gives a complementary projection `π : Z[S] → P` with `πj = id` and
`jπ = id - Z[i]Z[r]`, by the kernel universal property and monicity of `j`.
Choose a finite clopen branch representation of `jφ` by Lemma 10.11(ii). For any
`s` outside the range of `i`, the element `[s] - [i(r(s))]` belongs to the image of
`jφ` on point evaluation: apply `φ⁻¹` to `π[s]`. By Lemma 10.11(i), its preimage
is a finite integral combination of points of `X`. Expanding using the branch
formula, its coefficient at `s` is 1. Thus at least one branch hits `s`; otherwise
every contribution to that coefficient is zero, even with repeated values or
cancellation. Each branch domain is compact, so its image is closed in `S`.
Their finite union contains the dense complement of the section image and hence
equals `S`.

Let `Y` be the finite disjoint union of all branch domains, counting each branch
occurrence separately, and let `m` be the number of occurrences. The resulting
continuous map `q : Y → S` is surjective. Each clopen domain and its complement
are compact Hausdorff and have cardinality at most `|X| < κ`. The finite union
`Y` also has cardinality less than `κ`, by the finite-product cardinal bound;
no regularity of `κ` is needed. By Lemma 10.8, extremal disconnectedness of `S`
gives a continuous section `σ : S → Y`, so `Z[S]` is a retract of `Z[Y]`.

The finite disjoint-union formula gives `Z[Y] ≅ ⊕ₐ Z[Uₐ]`. For each clopen branch
domain `Uₐ`, the decomposition `X = Uₐ ⊔ (X ∖ Uₐ)` makes `Z[Uₐ]` a retract of
`Z[X]`, including when the domain is empty. Taking these maps componentwise and
using `φ` gives `I : Z[Y] → P^⊕m` and `R : P^⊕m → Z[Y]` with `RI = id`.
Compose the three retractions: set `a = I Z[σ] Z[i]` and `b = Z[r] Z[q] R`.
Associativity, `RI = id`, `qσ = id`, and `ri = id` give `ba = id` as an equality
of sheaf morphisms. Point evaluation is used only for the coverage argument.

No nonemptiness assumption is imposed on `X`. If it is empty, all branch images
are empty, contradicting density and nonemptiness of `S`. Likewise an empty
branch family cannot cover `S`. The conclusion permits `m = 0` syntactically,
as the paper does; the hypotheses force a nonempty branch family in the proof.
-/
theorem free_kernel_finite_split_factorization
    (S T X : TestSpaceCategory κ)
    [Nonempty S.obj] [Nonempty T.obj]
    [ExtremallyDisconnected S.obj] [ExtremallyDisconnected T.obj]
    [ExtremallyDisconnected X.obj]
    (i : T ⟶ S) (r : S ⟶ T) (hri : i ≫ r = 𝟙 T)
    (hdense : Dense (Set.range (ConcreteCategory.hom (C := CompHaus) i.hom))ᶜ)
    (φ : freeCondensedAbelian hκ X ≅ kernel (freeCondensedMap hκ r)) :
    let P := kernel (freeCondensedMap hκ r)
    ∃ m : ℕ,
      ∃ a : freeCondensedAbelian hκ T ⟶ biproduct (fun _ : Fin m ↦ P),
        ∃ b : biproduct (fun _ : Fin m ↦ P) ⟶ freeCondensedAbelian hκ T,
          a ≫ b = 𝟙 (freeCondensedAbelian hκ T) := by
  classical
  let f := freeCondensedMap hκ r
  let g : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ S :=
    φ.hom ≫ kernel.ι f
  obtain ⟨R⟩ := ((finiteBranchRepresentations hκ X S).2
    (inferInstance : ExtremallyDisconnected X.obj) g).1
  let J := Σ p : Fin R.pieceCount, Fin (R.branchCount p)
  let m := Fintype.card J
  let eJ : Fin m ≃ J := (Fintype.equivFin J).symm
  let UJ : J → TestSpaceCategory κ := fun j ↦
    clopenTestSpace X (R.piece j.1)
  let BJ : ∀ j, UJ j ⟶ S := fun j ↦ R.branch j.1 j.2
  have hext : ∀ j : J, ∃ F : C(X.obj, S.obj),
      ∀ x : (UJ j).obj, F x.val = (BJ j).hom x := by
    intro j
    exact exists_continuousMap_extension_of_isClopen (R.piece j.1).isClopen
      (⟨(BJ j).hom, (BJ j).hom.hom.hom.continuous⟩ : C((UJ j).obj, S.obj))
  choose F hFrestrict using hext
  let qbranchJ : ∀ j : J, X ⟶ S := fun j ↦
    ObjectProperty.homMk (ConcreteCategory.ofHom (F j))
  have houtside : (Set.range (ConcreteCategory.hom (C := CompHaus) i.hom))ᶜ ⊆
      ⋃ j : J, Set.range (ConcreteCategory.hom (C := CompHaus) (qbranchJ j).hom) := by
    intro z hz
    obtain ⟨p, a, x, hx⟩ := free_kernel_branch_image_cover hκ S T X i r hri φ R z hz
    let j : J := ⟨p, a⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    refine ⟨x.val, ?_⟩
    have hr := hFrestrict j x
    change (qbranchJ j).hom x.val = _ at hr
    exact hr.trans hx
  have hclosed : IsClosed
      (⋃ j : J, Set.range (ConcreteCategory.hom (C := CompHaus) (qbranchJ j).hom)) := by
    apply isClosed_iUnion_of_finite
    intro j
    exact (qbranchJ j).hom.hom.hom.continuous.isClosedMap.isClosed_range
  have hFcover : (⋃ j : J, Set.range (ConcreteCategory.hom (C := CompHaus) (qbranchJ j).hom)) =
      Set.univ := by
    rw [← hclosed.closure_eq]
    exact dense_iff_closure_eq.mp (hdense.mono houtside)
  have hq : ∀ z : S.obj, ∃ j x, (qbranchJ j).hom x = z := by
    intro z
    have hz : z ∈ (⋃ j : J, Set.range (ConcreteCategory.hom (C := CompHaus) (qbranchJ j).hom)) := by
      rw [hFcover]
      trivial
    rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    rcases hj with ⟨x, hx⟩
    exact ⟨j, x, hx⟩
  let Y := testSpaceFiniteCoproduct hκ (fun _ : Fin m ↦ X)
  let ec := finiteCoproductIndexEquiv.{u, 0} (Fin m)
  let q : Y ⟶ S := ObjectProperty.homMk
    (CompHausLike.finiteCoproduct.desc (fun _ ↦ X.obj)
      (fun k ↦ (qbranchJ (eJ (ec k))).hom))
  have hsurj : Function.Surjective q.hom := by
    intro z
    obtain ⟨j, x, hx⟩ := hq z
    refine ⟨⟨ec.symm (eJ.symm j), x⟩, ?_⟩
    change (qbranchJ (eJ (ec (ec.symm (eJ.symm j))))).hom x = z
    simp only [ec.apply_symm_apply, eJ.apply_symm_apply]
    exact hx
  obtain ⟨σ, hσ, hqσ⟩ :=
    (CompactT2.ExtremallyDisconnected.projective (A := S.obj))
      continuous_id q.hom.hom.hom.continuous hsurj
  let section_ : S ⟶ Y := ObjectProperty.homMk
    (ConcreteCategory.ofHom (⟨σ, hσ⟩ : C(S.obj, Y.obj)))
  have hsection : section_ ≫ q = 𝟙 S := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    exact congrFun hqσ
  let θ := freeCondensedFiniteCoproductIso hκ (fun _ : Fin m ↦ X)
  let Φ := biproduct.mapIso (fun _ : Fin m ↦ φ)
  dsimp only
  refine ⟨m,
    freeCondensedMap hκ i ≫ freeCondensedMap hκ section_ ≫ θ.inv ≫ Φ.hom,
    Φ.inv ≫ θ.hom ≫ freeCondensedMap hκ q ≫ freeCondensedMap hκ r, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hmapsection : freeCondensedMap hκ section_ ≫ freeCondensedMap hκ q = 𝟙 _ := by
    rw [← freeCondensedMap_comp, hsection, freeCondensedMap_id]
  rw [← Category.assoc (freeCondensedMap hκ section_) (freeCondensedMap hκ q),
    hmapsection, Category.id_comp, ← freeCondensedMap_comp, hri, freeCondensedMap_id]


end

end Paper
