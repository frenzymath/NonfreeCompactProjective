import Paper.Codes.SourceStage

/-!
# Order of the source insertion tags

Source: Definition 7.11 and Proposition 7.14, printed pp. 49–52 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The literal source tags preserve and reflect the order of insertion indices.
Source: the ordinal interpretation of the indices in Definition 7.11, p. 49.
The equality of cardinals only transports the ordinal carrier; its canonical
order isomorphism to the bounded ordinals preserves and reflects order. -/
theorem stageCodeSourceTag_le_iff {F : TestFamily.{u}}
    (hlam : F.lam = Cardinals.lam.{u}) (α κ : F.Index) :
    (stageCodeSourceTag hlam α).val ≤ (stageCodeSourceTag hlam κ).val ↔ α ≤ κ := by
  have hcast (κ₀ κ₁ : Cardinal.{u}) (h : κ₀ = κ₁) (a b : κ₀.ord.ToType) :
      cast (congrArg (fun κ ↦ κ.ord.ToType) h) a ≤
        cast (congrArg (fun κ ↦ κ.ord.ToType) h) b ↔ a ≤ b := by
    subst κ₁
    rfl
  change (Ordinal.ToType.mk.symm _ : Set.Iio _) ≤
    (Ordinal.ToType.mk.symm _ : Set.Iio _) ↔ _
  rw [Ordinal.ToType.mk.symm.le_iff_le]
  exact hcast F.lam Cardinals.lam hlam α κ

end Paper
