import Paper.Tree.TaggedSumData
import Paper.Tree.ShiftRestriction

/-!
# Closure of the tagged tree union

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11 and the first
verification paragraph on pages 26--27.
-/

namespace Paper.TaggedSum

universe u

/-- The common-root carrier of the tagged summands is a tree.

Source: the final sentence of the restriction verification following Definition 4.11,
`literature/nonfree_tree_algebra_lecture.pdf`, pages 26--27.

Proof: The carrier contains the root by its first defining alternative.  For a carrier
member, split on that alternative.  A root member restricts to the root, which remains
in the carrier.  A displayed nonroot member is `shift lam H xi v` for a tag `xi` and a
nonroot `v` in `K xi`.  Closure of the tree `K xi` puts `v.restrict i m` back in the same
summand.  The restriction-commutation identity identifies the restriction of the shifted
node with `shift lam H xi (v.restrict i m)`.  If the source restriction is the root this
is the common root; otherwise it is another displayed nonroot member.  Hence every total
restriction of every carrier member is again in the carrier, exactly the two fields of
`Paper.Tree (labels lam H)`.  The argument also covers an empty tag set and lambda zero,
where the carrier is just the root.
-/
theorem tagged_tree_closure (lam : Ordinal.{u}) (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio lam) (K : H → Tree (Set.Iio lam)) :
    (RawNode.root : RawNode (labels lam H)) ∈ carrier lam H K ∧
      ∀ ⦃w : RawNode (labels lam H)⦄, w ∈ carrier lam H K →
        ∀ (i : ℕ) (m : Fin 3), w.restrict i m ∈ carrier lam H K := by
  classical
  refine ⟨Or.inl rfl, ?_⟩
  intro w hw i m
  rcases hw with rfl | ⟨xi, v, hv, _, rfl⟩
  · exact Or.inl rfl
  · rw [restrict_shift]
    by_cases h : v.restrict i m = .root
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr ⟨xi, v.restrict i m, (K xi).restrict_mem hv i m, h, rfl⟩

end Paper.TaggedSum
