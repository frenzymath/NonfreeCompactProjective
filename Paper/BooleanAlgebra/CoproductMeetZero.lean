import Paper.BooleanAlgebra.RectangleTest
import Paper.BooleanAlgebra.FiniteMeetFibers

universe u v w

namespace Paper

/-- A finite meet of tagged copy inputs is zero exactly when one grouped entry is zero.

Source: the second rectangle test in Lemma 7.13, p. 51, using Lemma 2.17,
pp. 8--9 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Group the original meet by copy labels. Each inclusion preserves the
finite meet inside its fiber. This is the rectangle whose support is the
finite image of the copy-label map. Apply the rectangle test and negate its
nonzero criterion. An empty support is the unit and has no zero entry. -/
lemma coproduct_finset_inf_zero_iff {E : Type u} [BooleanAlgebra E] [Nontrivial E]
    (copies : BooleanCoproductData.{0,u,u} (fun _ : ℕ ↦ E))
    {α : Type v} (F : Finset α) (copy : α → ℕ) (g : α → E) :
    F.inf (fun j ↦ copies.inclusion (copy j) (g j)) = ⊥ ↔
      ∃ m ∈ F.image copy, (F.filter (fun j ↦ copy j = m)).inf g = ⊥ := by
  classical
  let M := F.image copy
  let entry : ℕ → E := fun m ↦ (F.filter (fun j ↦ copy j = m)).inf g
  have hgroup : F.inf (fun j ↦ copies.inclusion (copy j) (g j)) =
      M.inf (fun m ↦ copies.inclusion m (entry m)) := by
    rw [finset_inf_fibers F copy]
    apply Finset.inf_congr rfl
    intro m hm
    dsimp [entry]
    rw [map_finset_inf]
    apply Finset.inf_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
    rfl
  have hrectangle : booleanRectangle copies.inclusion M (fun m ↦ entry m.1) =
      M.inf (fun m ↦ copies.inclusion m (entry m)) := by
    unfold booleanRectangle
    exact Finset.inf_attach M (fun m ↦ copies.inclusion m (entry m))
  have htest := (rectangleTest copies.inclusion copies.isCoproduct).1 M (fun m ↦ entry m.1)
  rw [hrectangle] at htest
  rw [hgroup]
  constructor
  · intro hz
    by_contra hn
    have hall : ∀ m : M, entry m.1 ≠ ⊥ := by
      intro m hm
      exact hn ⟨m.1, m.2, hm⟩
    exact (htest.mpr hall) hz
  · rintro ⟨m, hm, hzero⟩
    apply bot_unique
    calc
      M.inf (fun m ↦ copies.inclusion m (entry m)) ≤ copies.inclusion m (entry m) :=
        Finset.inf_le hm
      _ = ⊥ := by
        change entry m = ⊥ at hzero
        rw [hzero, map_bot]

end Paper
