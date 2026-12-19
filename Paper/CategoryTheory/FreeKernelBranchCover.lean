import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Paper.CategoryTheory.FreeMapBracket
import Paper.CategoryTheory.SplitKernel
import Targets.FiniteBranchRepresentations

/-!
# Branch images of a free split kernel

Source: proof of Theorem 10.14, Step 1, printed p. 71 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

namespace Paper

/-- Every point off the section occurs in a branch of the free kernel inclusion.

Source: Theorem 10.14, Step 1, p. 71. Write `g = φ ≫ kernel.ι` and let `π`
be the complementary kernel projection. For `z` outside the section image,
`g(φ⁻¹(π[z])) = [z] - [i(r(z))]`, whose coefficient at `z` is one. If no branch
hit `z`, the pointwise branch formula would make that coefficient vanish on
every generator of `Z[X](∗)`, and hence on every element by free-group induction.
This contradicts the preceding coefficient-one identity. Repeated branches,
zero coefficients, cancellation, and empty branch pieces require no exceptions.
-/
theorem free_kernel_branch_image_cover {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ)
    (S T X : TestSpaceCategory κ)
    [ExtremallyDisconnected X.obj]
    (i : T ⟶ S) (r : S ⟶ T) (hri : i ≫ r = 𝟙 T)
    (φ : freeCondensedAbelian hκ X ≅ kernel (freeCondensedMap hκ r))
    (R : FiniteBranchRepresentation hκ
      (φ.hom ≫ kernel.ι (freeCondensedMap hκ r))) :
    ∀ (z : S.obj), z ∉ Set.range (ConcreteCategory.hom (C := CompHaus) i.hom) →
      ∃ p a x, (R.branch p a).hom x = z := by
  intro z hz
  let s := freeCondensedMap hκ i
  let f := freeCondensedMap hκ r
  have hs : s ≫ f = 𝟙 _ := by dsimp [s, f]; rw [← freeCondensedMap_comp, hri, freeCondensedMap_id]
  let e : SplitEpi f := ⟨s, hs⟩
  let j : kernel f ⟶ freeCondensedAbelian hκ S := kernel.ι f
  let π : freeCondensedAbelian hκ S ⟶ kernel f := splitKernelProjection f e
  let g : freeCondensedAbelian hκ X ⟶ freeCondensedAbelian hκ S := φ.hom ≫ j
  have hformula := ((finiteBranchRepresentations hκ X S).2 (inferInstance) g).2 R
  by_contra hnone
  push Not at hnone
  have hgen : ∀ x : X.obj,
      FreeAbelianGroup.coeff z ((freeCondensedPointEquiv hκ S).symm
        (g.hom.app (op (pointTestSpace hκ))
          (freeCondensedBracket hκ X (pointTestSpace hκ)
            (testSpacePointMap hκ X x)))) = 0 := by
    intro x
    obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp
      (show x ∈ (⋃ p, (R.piece p : Set X.obj)) from by rw [R.covers]; trivial)
    let xp : (clopenTestSpace X (R.piece p)).obj := ⟨x, hxp⟩
    have hf := hformula p xp
    rw [show (freeCondensedPointEquiv hκ S).symm
        (g.hom.app (op (pointTestSpace hκ))
          (freeCondensedBracket hκ X (pointTestSpace hκ)
            (testSpacePointMap hκ X x))) = _ by simpa [xp] using hf]
    simp only [map_sum, map_zsmul]
    apply Finset.sum_eq_zero
    intro a ha
    have hne := hnone p a xp
    have hco : FreeAbelianGroup.coeff z
        (FreeAbelianGroup.of ((R.branch p a).hom xp)) = 0 := by
      simp [FreeAbelianGroup.coeff, FreeAbelianGroup.toFinsupp, hne]
    rw [hco, smul_zero]
  let H : FreeAbelianGroup X.obj →+ ℤ :=
    (FreeAbelianGroup.coeff z).comp ((freeCondensedPointEquiv hκ S).symm.toAddMonoidHom.comp
      ((AddCommGrpCat.Hom.hom (g.hom.app (op (pointTestSpace hκ)))).comp
        (freeCondensedPointEquiv hκ X).toAddMonoidHom))
  have hH : ∀ w, H w = 0 := by
    intro w
    induction w using FreeAbelianGroup.induction_on with
    | zero => simp [H]
    | of x =>
      have hbr : (freeCondensedPointEquiv hκ X) (FreeAbelianGroup.of x) =
          freeCondensedBracket hκ X (pointTestSpace hκ)
            (testSpacePointMap hκ X x) := by
        rw [← FreeAbelianGroup.lift_apply_of
          (fun y ↦ freeCondensedBracket hκ X (pointTestSpace hκ)
            (testSpacePointMap hκ X y)) x]
        rfl
      change FreeAbelianGroup.coeff z
        ((freeCondensedPointEquiv hκ S).symm
          ((AddCommGrpCat.Hom.hom (g.hom.app (op (pointTestSpace hκ))))
            ((freeCondensedPointEquiv hκ X) (FreeAbelianGroup.of x)))) = 0
      rw [hbr]
      exact hgen x
    | neg x ih => simpa [H] using congrArg Neg.neg ih
    | add x y hx hy => simpa [H] using congrArg₂ (· + ·) hx hy
  let qz := freeCondensedBracket hκ S (pointTestSpace hκ) (testSpacePointMap hκ S z)
  let v := π.hom.app (op (pointTestSpace hκ)) qz
  let us := φ.inv.hom.app (op (pointTestSpace hκ)) v
  let ux := (freeCondensedPointEquiv hκ X).symm us
  have hux : (freeCondensedPointEquiv hκ X) ux = us :=
    (freeCondensedPointEquiv hκ X).apply_symm_apply us
  have hcomp : (φ.inv ≫ φ.hom ≫ j).hom.app (op (pointTestSpace hκ)) v =
      j.hom.app (op (pointTestSpace hκ)) v := by rw [φ.inv_hom_id_assoc]
  have hgux : g.hom.app (op (pointTestSpace hκ))
      ((freeCondensedPointEquiv hκ X) ux) = j.hom.app (op (pointTestSpace hκ)) v := by
    rw [hux]; exact hcomp
  have hpt : j.hom.app (op (pointTestSpace hκ)) v = qz -
      (f ≫ s).hom.app (op (pointTestSpace hκ)) qz := by
    calc
      j.hom.app (op (pointTestSpace hκ)) v = (π ≫ j).hom.app
          (op (pointTestSpace hκ)) qz := rfl
      _ = (𝟙 (freeCondensedAbelian hκ S) - f ≫ s).hom.app
          (op (pointTestSpace hκ)) qz := by rw [splitKernelProjection_ι f e]
      _ = _ := rfl
  have hsr : (f ≫ s).hom.app (op (pointTestSpace hκ)) qz =
      freeCondensedBracket hκ S (pointTestSpace hκ)
        (testSpacePointMap hκ S (i.hom (r.hom z))) := by
    change (s.hom.app (op (pointTestSpace hκ)))
      ((f.hom.app (op (pointTestSpace hκ))) qz) = _
    rw [freeCondensedMap_bracket hκ r (pointTestSpace hκ) (testSpacePointMap hκ S z),
      freeCondensedMap_bracket hκ i (pointTestSpace hκ) (testSpacePointMap hκ S z ≫ r)]
    congr 1
  have htarget : (freeCondensedPointEquiv hκ S).symm
      (g.hom.app (op (pointTestSpace hκ))
        ((freeCondensedPointEquiv hκ X) ux)) =
      FreeAbelianGroup.of z - FreeAbelianGroup.of (i.hom (r.hom z)) := by
    rw [hgux, hpt, hsr]
    dsimp [qz]
    rw [← FreeAbelianGroup.lift_apply_of
      (fun y ↦ freeCondensedBracket hκ S (pointTestSpace hκ)
        (testSpacePointMap hκ S y)) z]
    rw [← FreeAbelianGroup.lift_apply_of
      (fun y ↦ freeCondensedBracket hκ S (pointTestSpace hκ)
        (testSpacePointMap hκ S y)) (i.hom (r.hom z))]
    rw [← map_sub]
    exact (freeCondensedPointEquiv hκ S).left_inv _
  have hneq : i.hom (r.hom z) ≠ z := by
    intro hz'
    exact hz ⟨r.hom z, hz'⟩
  have hc : FreeAbelianGroup.coeff z
      (FreeAbelianGroup.of z - FreeAbelianGroup.of (i.hom (r.hom z))) = 1 := by
    simp [FreeAbelianGroup.coeff, FreeAbelianGroup.toFinsupp, hneq]
  have hzero := hH ux
  rw [show H ux = FreeAbelianGroup.coeff z
      ((freeCondensedPointEquiv hκ S).symm
        (g.hom.app (op (pointTestSpace hκ))
          ((freeCondensedPointEquiv hκ X) ux))) by rfl, htarget, hc] at hzero
  exact one_ne_zero hzero

end Paper
