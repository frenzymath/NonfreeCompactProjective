import Paper.CategoryTheory.GlobalFreeEnlargementTrans

/-! # Bound comparison agrees with direct enlargement at larger bounds

Source: Definition 10.4, Proposition 10.16 and §10.5, pp. 67 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u

open CategoryTheory Opposite

namespace Paper

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The two-bound comparison agrees with direct enlargement after passing
beyond its chosen common bound. Source: §10.5, p. 73. Proof: express both
direct enlargements as composites through the chosen common bound, then
cancel the inverse pair at the second representative. -/
theorem globalFreeBoundComparison_to_common {κ μ ν : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hμ : IsUncountableStrongLimit μ)
    (hν : IsUncountableStrongLimit ν) (h : globalFreeCommonBound κ μ < ν)
    (X : CompHaus.{u}) (hXκ : Cardinal.mk X < κ) (hXμ : Cardinal.mk X < μ) :
    (globalFreeBoundComparison hκ hμ X hXκ hXμ).hom ≫
      (globalFreeEnlargeIso hμ hν ((globalFreeCommonBound_right κ μ).trans h)
        ⟨X, hXμ⟩).hom =
      (globalFreeEnlargeIso hκ hν ((globalFreeCommonBound_left κ μ).trans h)
        ⟨X, hXκ⟩).hom := by
  rw [← globalFreeEnlargeIso_trans hμ (globalFreeCommonBound_strongLimit κ μ) hν
    (globalFreeCommonBound_right κ μ) h]
  dsimp only [globalFreeBoundComparison, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact globalFreeEnlargeIso_trans hκ (globalFreeCommonBound_strongLimit κ μ) hν
    (globalFreeCommonBound_left κ μ) h _

end

end Paper
