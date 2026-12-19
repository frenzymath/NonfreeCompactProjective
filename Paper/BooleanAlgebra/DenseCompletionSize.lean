import Mathlib.SetTheory.Cardinal.Arithmetic
import Paper.BooleanAlgebra.CountableDenseJoins

open scoped Cardinal

universe u

namespace Paper.BooleanAlgebra

/-- A complete ccc Boolean algebra with a dense subalgebra of size at most `κ`
has size at most `κ` when `κ ^ ℵ₀ = κ`.

Source: proof of Lemma 8.6, p. 60 of `literature/nonfree_tree_algebra_lecture.pdf`.
Every element is the ambient join of a sequence from the dense subalgebra, so
the sequence-to-join function is surjective. Count its domain by `κ ^ ℵ₀`.
Zero padding includes finite antichains and the trivial algebra.
-/
theorem cardinal_mk_le_of_dense {C : Type u} [CompleteBooleanAlgebra C]
    (hC : IsCCC C) (A : BooleanSubalgebra C) (hA : Paper.IsOrderDense (A : Set C))
    {κ : Cardinal.{u}} (hpow : κ ^ ℵ₀ = κ) (hsize : Cardinal.mk A ≤ κ) :
    Cardinal.mk C ≤ κ := by
  have hsurj : Function.Surjective (fun a : ℕ → A ↦ ⨆ n, (a n : C)) := by
    intro x
    obtain ⟨a, _, _, ha⟩ := (exists_countable_disjoint_dense_join hC A hA x).2
    exact ⟨a, ha⟩
  calc
    Cardinal.mk C ≤ Cardinal.mk (ℕ → A) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.mk A ^ ℵ₀ := by simp
    _ ≤ κ ^ ℵ₀ := Cardinal.power_le_power_right hsize
    _ = κ := hpow

end Paper.BooleanAlgebra
