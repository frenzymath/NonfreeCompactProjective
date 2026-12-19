import Paper.BooleanAlgebra.RectangleRefinement

/-! # An unused factor below a nonzero element

Source: Lemma 8.4, p. 59 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe v w

namespace Paper

/-- In a countable coproduct, every nonzero element is compatible with all positive
elements of some unused factor.

Source: Lemma 8.4, p. 59. Choose a positive rectangle below the element by Lemma 2.17.
Its support is finite, so one natural-number index is absent. Adjoining any positive
element at that index gives a positive rectangle below the required meet. -/
theorem countableCoproduct_exists_free_factor {B : ℕ → Type v}
    [∀ i, BooleanAlgebra (B i)] [∀ i, Nontrivial (B i)]
    {H : Type w} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (hc : IsBooleanCoproduct B inclusion) (h : H) (hh : h ≠ ⊥) :
    ∃ m : ℕ, ∀ a : B m, a ≠ ⊥ → h ⊓ inclusion m a ≠ ⊥ := by
  classical
  obtain ⟨s, b, hb, hbh⟩ := (rectangleTest inclusion hc).2.2 h hh
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset s
  refine ⟨m, fun a ha heq ↦ ?_⟩
  have hpos := booleanRectangle_inf_factor_ne_bot inclusion hc s b
    (((rectangleTest inclusion hc).1 s b).1 hb) m a ha (fun hi ↦ (hm hi).elim)
  exact hpos (le_bot_iff.mp (heq ▸ inf_le_inf_right _ hbh))

end Paper
