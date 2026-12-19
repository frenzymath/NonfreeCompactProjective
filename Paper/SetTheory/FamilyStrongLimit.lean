import Paper.SetTheory.LargerStrongLimit

/-!
# A common strong-limit bound for a small family

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.1 and
the common-bound assembly paragraph of §10.5, pp. 65--66 and 73.
The index type is in the same universe as the cardinals being bounded.
-/

universe u

namespace Paper

/-- A small family of cardinal bounds, together with a prescribed initial
bound, has a common strictly larger uncountable strong-limit bound.

Source: Definition 10.1 and §10.5, pp. 65--66 and 73 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Each member of the family is at most its cardinal sum. Apply the
power-set-iteration existence theorem to the maximum of this sum and the
prescribed initial bound. The resulting strict inequality dominates both
the initial bound and every member of the family. The empty index type is
allowed, since the cardinal sum of an empty family is defined and the
pointwise conclusion is then vacuous.
-/
theorem exists_uncountableStrongLimit_gt_family (κ : Cardinal.{u})
    {ι : Type u} (bounds : ι → Cardinal.{u}) :
    ∃ μ : Cardinal.{u}, IsUncountableStrongLimit μ ∧ κ < μ ∧ ∀ i, bounds i < μ := by
  obtain ⟨μ, hμ, hlt⟩ := exists_uncountableStrongLimit_gt (max κ (Cardinal.sum bounds))
  refine ⟨μ, hμ, (le_max_left _ _).trans_lt hlt, fun i ↦ ?_⟩
  exact (Cardinal.le_sum bounds i).trans_lt ((le_max_right _ _).trans_lt hlt)

end Paper
