import Mathlib.Topology.ExtremallyDisconnected

/-!
# Extremal disconnectedness

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 9.3, page 64.

The paper's definition is exactly Mathlib's `ExtremallyDisconnected`. We use that class
directly: for a type `X` with a topology, its field
`ExtremallyDisconnected.open_closure` asserts
`∀ U : Set X, IsOpen U → IsOpen (closure U)`.

No compactness, separation, or nonemptiness assumption is part of this definition.
In particular, it applies to the empty space and to non-Hausdorff spaces. The empty
set and the whole space satisfy the required condition in every topology, since
their closures are themselves. This module introduces no alternative predicate.
-/
