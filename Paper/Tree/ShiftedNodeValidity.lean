import Paper.Tree.TaggedSumData

/-!
# Validity and length of shifted nodes

This module states the node-shape part of Definition 4.11 of
`literature/nonfree_tree_algebra_lecture.pdf`, pages 26–27.  The canonical
ambient label set and shift operation are supplied by `Paper.TaggedSum`.
-/

namespace Paper.TaggedSum

universe u

/-- Shifted nodes are valid nodes of the same length.

Source: Definition 4.11 and the verification of node shapes in
`literature/nonfree_tree_algebra_lecture.pdf`, pages 26–27.

Proof: The constructors of `RawNode` enforce validity over `labels lam H`.  The
root is fixed.  A terminal node with no preceding triple shifts its scalar; a
terminal node with a first triple shifts all three entries of that triple and
includes all later entries without changing their underlying ordinals.  The
strict increase of the shifted triple follows from strict monotonicity of ordinal
addition in its right argument.  A branch shifts its zeroth triple and includes
every later triple.  Thus every shape is preserved.  In all three cases the
number of triples, and hence the length, is unchanged.  The assumption that
`lam` is nonzero is part of the paper's setup, although the shape and length
calculation itself does not need to use it.
-/
theorem shifted_node_validity {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam)
    (K : H → Tree (Set.Iio lam)) (xi : H)
    (v : RawNode (Set.Iio lam)) (hv : v ∈ K xi) :
    (shift lam H xi v).length = v.length := by
  cases v with
  | root => rfl
  | terminal ts a => cases ts <;> simp [shift, RawNode.length]
  | branch f => rfl

end Paper.TaggedSum
