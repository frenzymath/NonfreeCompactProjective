import Paper.BooleanAlgebra.TestFamily
import Paper.BooleanAlgebra.GeneratedSize

open scoped Cardinal

universe u

namespace Paper.TestFamily

/-- Every countable coproduct factor of a test family has size at most `λ`.

Source: the paragraph following Definition 7.5, p. 46 of
`literature/nonfree_tree_algebra_lecture.pdf`. Use all elements of each copy
as generators. Their indexing type is `ℕ × Eγ`, of size at most `λ × λ = λ`.
The coproduct generation property and the finite-expression bound finish.
-/
theorem cardinal_mk_G_le (F : TestFamily.{u}) (γ : F.Index) :
    Cardinal.mk (F.G γ) ≤ F.lam := by
  let f : ℕ × F.E γ → F.G γ := fun p ↦ (F.factor γ).inclusion p.1 p.2
  have hf : Cardinal.mk (Set.range f) ≤ F.lam := by
    refine Cardinal.mk_range_le.trans ?_
    calc
      Cardinal.mk (ℕ × F.E γ) = ℵ₀ * Cardinal.mk (F.E γ) := by simp
      _ ≤ F.lam * F.lam := mul_le_mul' F.uncountable.le (F.size_le γ)
      _ = F.lam := Cardinal.mul_eq_self F.uncountable.le
  apply cardinal_mk_le_of_booleanSubalgebra_closure_eq_top
    (Set.range f) F.uncountable.le F.power_aleph0 hf
  apply top_unique
  intro x _
  apply (F.factor γ).isCoproduct.generates
    (BooleanSubalgebra.closure (Set.range f) : Set (F.G γ))
    (fun p ↦ BooleanSubalgebra.subset_closure ⟨(p.1, p.2), rfl⟩)
    (BooleanSubalgebra.bot_mem)
    (fun h ↦ BooleanSubalgebra.compl_mem h)
    (fun h k ↦ BooleanSubalgebra.inf_mem h k)
    (fun h k ↦ BooleanSubalgebra.sup_mem h k) x

end Paper.TestFamily
