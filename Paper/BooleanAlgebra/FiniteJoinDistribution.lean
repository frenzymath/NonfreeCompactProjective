import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.CompleteBooleanAlgebra

/-! # Finite meets of countable joins

This is the finite distributivity calculation in the proof of Lemma 7.15, p. 53
of `literature/nonfree_tree_algebra_lecture.pdf`, using Lemma 6.2, p. 36.
-/

namespace Paper

/-- A finite meet of countable joins is the join over all finite index choices.

Proof: Induct on the finite set. The empty meet and empty choice both give top.
At an insertion, distribute the new countable join across the previous join.
An index for the inserted position together with the old choices is equivalent
to a choice on the enlarged set; use that equivalence to reindex the join. -/
theorem finset_inf_iSup_nat {C : Type*} [CompleteBooleanAlgebra C] {α : Type*}
    [DecidableEq α] (s : Finset α) (f : α → ℕ → C) :
    s.inf (fun a ↦ ⨆ k, f a k) =
      ⨆ g : ∀ i, i ∈ s → ℕ,
        s.attach.inf (fun a ↦ f a.1 (g a.1 a.2)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.attach_empty]
    exact le_antisymm (le_iSup_of_le (fun _ _ ↦ 0) le_rfl) le_top
  | @insert a s ha ih =>
    rw [Finset.inf_insert, ih, iSup_inf_iSup]
    let e := Finset.insertPiProdEquiv (fun _ : α => ℕ) ha
    apply (e.symm.surjective.iSup_congr _)
    intro g
    simp only [e]
    rw [Finset.attach_insert, Finset.inf_insert, Finset.inf_image]
    simp [Finset.insertPiProdEquiv, Finset.prodPiInsert]
    congr 1
    apply Finset.inf_congr rfl
    intro b hb
    simp [ne_of_mem_of_not_mem b.2 ha]


end Paper
