import Paper.Tree.BoundedSupportCardinality
import Paper.Tree.Algebra
import Paper.BooleanAlgebra.GeneratedSize

/-!
# Cardinal bound for a tree algebra with bounded labels

Source: the label and finite-expression count in Proposition 7.22, p. 57 of
`literature/nonfree_tree_algebra_lecture.pdf`. The existing bounded-support count
handles all raw nodes; the generated-algebra bound then handles their Boolean algebra.
-/

universe u

namespace Paper

/-- A tree whose labels lie below `β` has an algebra of size at most `κ` when the
label interval has size at most the infinite cardinal `κ` and `κ ^ ℵ₀ = κ`.

Source: Proposition 7.22, p. 57 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: every scalar in a raw node is one of its labels, hence lies below `β`.
The inclusion of the tree's node subtype into the raw nodes with bounded support is
injective. The bounded-support cardinal theorem therefore bounds the node type by `κ`.
The generator range has no larger cardinality. The presentation says that this range
generates the entire algebra; the finite-expression cardinal bound finishes the proof.
The root and scalar-only terminal nodes are included, and no branch is required.
-/
theorem Tree.cardinal_algebra_le {β : Ordinal.{u}} (I : Tree (Set.Iio β))
    (hβ : 0 < β) (κ : Cardinal.{u + 1})
    (hB : Cardinal.mk (Set.Iio β) ≤ κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hpow : κ ^ Cardinal.aleph0 = κ) : Cardinal.mk I.Algebra ≤ κ := by
  have hs : ∀ v : RawNode (Set.Iio β), v.scalarSupport ⊆ Set.Iio β := by
    intro v a ha
    cases v with
    | root => exact ha.elim
    | terminal ts c =>
      rcases ha with h | ⟨t, _, m, rfl⟩
      · exact h ▸ c.property
      · exact (t m).property
    | branch f =>
      rcases ha with ⟨n, m, rfl⟩
      exact (f n m).property
  have hnodes : Cardinal.mk I.Node ≤ κ := by
    exact (Cardinal.mk_le_of_injective
      (f := fun v : I.Node ↦ (⟨v.val, hs v.val⟩ :
        {v : RawNode (Set.Iio β) // v.scalarSupport ⊆ Set.Iio β}))
      (fun a b h ↦ Subtype.ext (congrArg
        (fun w : {v : RawNode (Set.Iio β) // v.scalarSupport ⊆ Set.Iio β} ↦ w.val) h))).trans
      (RawNode.cardinal_boundedSupport_le _ β hβ κ hB hκ hpow)
  apply cardinal_mk_le_of_booleanSubalgebra_closure_eq_top
    (Set.range I.generator) hκ hpow (Cardinal.mk_range_le.trans hnodes)
  apply top_unique
  intro b _
  exact I.presentation.generates (BooleanSubalgebra.closure (Set.range I.generator))
    (fun v ↦ BooleanSubalgebra.subset_closure ⟨v, rfl⟩)
    BooleanSubalgebra.bot_mem
    (fun ha ↦ BooleanSubalgebra.compl_mem ha)
    (fun ha hb ↦ BooleanSubalgebra.inf_mem ha hb)
    (fun ha hb ↦ BooleanSubalgebra.sup_mem ha hb) b

end Paper
