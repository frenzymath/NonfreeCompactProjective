import Mathlib.Order.BooleanSubalgebra
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.DenseSubalgebra

/-!
# Transfer of the countable chain condition

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.10,
first assertion, p. 39.

The countable chain condition passes from an order-dense Boolean subalgebra
to its ambient Boolean algebra.
-/

namespace Paper.BooleanAlgebra

/-- The countable chain condition transfers from a dense Boolean subalgebra.

Source: Lemma 6.10 (Countable joins from a dense algebra), first assertion,
p. 39 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Let `M` be any set of positive pairwise disjoint elements of `C`. For each
`m ∈ M`, density supplies an element `a_m ∈ A` with `⊥ < a_m ≤ m`; choice makes
these selections simultaneously. If `m` and `m'` are distinct members of `M`,
then `a_m ≤ m` and `a_m' ≤ m'`, so `a_m` and `a_m'` are disjoint. The selected
elements are also distinct: if `a_m = a_m'`, their common positive value lies
below `m ⊓ m' = ⊥`, a contradiction. Thus the selected elements form a set of
positive pairwise disjoint elements of `A`, and the ccc of `A` makes that set
countable. The map `m ↦ a_m` is injective, so `M` is countable. Since every
positive pairwise disjoint subset of `C` is countable, `C` is ccc. The empty
antichain is included automatically, and no completeness assumption is used.
-/
theorem isCCC_of_dense_subalgebra {C : Type*} [BooleanAlgebra C]
    (A : BooleanSubalgebra C) (hA : Paper.IsDenseSubalgebra A)
    (hA_ccc : IsCCC A) : IsCCC C := by
  classical
  intro s hs hpair
  choose w hw_mem hw_pos hw_le using fun m : s =>
    hA m (bot_lt_iff_ne_bot.mpr (hs m.1 m.2))
  let g : s → A := fun m => ⟨w m, hw_mem m⟩
  let N : Set A := Set.range g
  have hN_pos : ∀ a ∈ N, a ≠ ⊥ := by
    rintro _ ⟨m, rfl⟩ hzero
    have hzero' : w m = (⊥ : C) := by
      exact congrArg (fun a : A => (a : C)) hzero
    exact (ne_of_gt (hw_pos m)) hzero'
  have hN_pair : N.PairwiseDisjoint id := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
    change Disjoint (g m) (g n)
    rw [disjoint_iff]
    apply Subtype.ext
    change w m ⊓ w n = (⊥ : C)
    have hmn' : (m : C) ≠ n := by
      intro h
      exact hmn (congrArg g (Subtype.ext h))
    exact disjoint_iff.mp ((hpair.disjoint_of_ne m.2 n.2 hmn').mono (hw_le m) (hw_le n))
  have hN_countable : N.Countable := hA_ccc N hN_pos hN_pair
  let _ : Countable N := hN_countable.to_subtype
  have hg_inj : Function.Injective g := by
    intro m n hmn
    apply Subtype.ext
    by_contra hmn'
    have hdisj : Disjoint (w m) (w n) :=
      (hpair.disjoint_of_ne m.2 n.2 hmn').mono (hw_le m) (hw_le n)
    have hw_eq : w m = w n := congrArg (fun a : A => (a : C)) hmn
    have hself : Disjoint (w m) (w m) := by
      rw [← hw_eq] at hdisj
      exact hdisj
    exact (ne_of_gt (hw_pos m)) (disjoint_self.mp hself)
  have hs_countable : Countable s := by
    let e : s → N := fun m => ⟨g m, ⟨m, rfl⟩⟩
    apply (show Function.Injective e from ?_).countable
    intro m n hmn
    exact hg_inj (congrArg (fun z : N => (z : A)) hmn)
  exact hs_countable.to_set

end Paper.BooleanAlgebra
