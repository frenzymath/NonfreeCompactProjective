import Paper.Tree.StationarySum

/-!
# Tagged node parameters for stage codes

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 7.11, p. 49,
using the literal tagged-sum construction of Definition 4.11, pp. 26–27.
The maps include the root and every finite or infinite generator node; the
stage marker is the shifted length-one zero node.
-/

universe v

namespace Paper

/-- The explicit shift of a node in `I_xi` belongs to the stationary tagged sum.

Source: Definition 4.11, pp. 26–27, used in Definition 7.11, p. 49.
Proof: the root shifts to the common root. Every nonroot shifted node is a
member of the displayed carrier, witnessed by its tag and original node.
-/
theorem stageCode_shift_mem (H : Set (Ordinal.{v}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{v}).ord) (xi : H)
    (node : (stationarySummands H hH xi).Node) :
    TaggedSum.shift (Cardinals.lam.{v}).ord H xi node.val ∈ stationaryTaggedSum H hH := by
  change _ = RawNode.root ∨ _
  by_cases h : node.val = .root
  · left
    simp [h, TaggedSum.shift]
  · exact Or.inr ⟨xi, node.val, node.property, h, rfl⟩

/-- The literal tagged generator node `η♯` of Definition 7.11, p. 49, including
the common root when `η` is the root. Only coordinate zero is shifted. -/
noncomputable def stageCodeTaggedNode (H : Set (Ordinal.{v}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{v}).ord) (xi : H)
    (node : (stationarySummands H hH xi).Node) : (stationaryTaggedSum H hH).Node :=
  ⟨TaggedSum.shift (Cardinals.lam.{v}).ord H xi node.val,
    stageCode_shift_mem H hH xi node⟩

/-- The marker `t_xi = (lambda * xi)` in Definition 7.11, p. 49. It is the
tagged image of the length-one scalar node `(0)` in `I_xi`. -/
noncomputable def stageCodeMarker (H : Set (Ordinal.{v}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{v}).ord) (xi : H) :
    (stationaryTaggedSum H hH).Node :=
  stageCodeTaggedNode H hH xi
    ⟨.terminal [] ⟨0, Cardinal.ord_pos.mpr (Cardinal.succ_pos _)⟩,
      terminal_mem_stationaryTree _ _ _⟩

end Paper
