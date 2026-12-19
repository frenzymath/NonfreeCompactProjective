import Paper.Tree.ScalarSupportRestriction
import Paper.Tree.TaggedSumSupportShift

/-!
# Restriction monotonicity of tagged support

Source: the closure paragraph after Definition 4.11, page 27, and the first paragraph
of the proof of Lemma 4.14, page 29, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.TaggedSum

universe u

/-- Taking a total restriction of a tagged carrier member cannot enlarge its support.
Source: Definition 4.11, page 27; Lemma 4.14, page 29.

Proof: The root is fixed and its support is empty. Write a nonroot carrier member as
the shift of a source member. Construction validity commutes its restriction with the
shift and summand closure supplies membership of the source restriction. If that source
restriction is the root, the resulting support is empty. Otherwise the support formula
on both displayed nodes is the same tag inserted into the corresponding unshifted scalar
support. Scalar-support restriction monotonicity gives the inclusion after inserting the
same tag. This also covers restrictions fixing finite nodes and all branch restrictions.
-/
theorem support_restrict_subset (lam : Ordinal.{u}) (hlam : 0 < lam)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam)
    (K : H → Tree (Set.Iio lam)) (w : RawNode (labels lam H))
    (hw : w ∈ carrier lam H K) (i : ℕ) (m : Fin 3) :
    support lam H K (w.restrict i m) ⊆ support lam H K w := by
  rcases hw with rfl | ⟨xi, v, hv, hnv, rfl⟩
  · intro a ha
    exact (ha.1 rfl).elim
  · rw [(construction_validity lam hlam H hH K).2.2.1 xi v hv i m]
    by_cases hr : v.restrict i m = .root
    · rw [hr]
      intro a ha
      exact (ha.1 rfl).elim
    · rw [support_shift lam hlam H hH K xi (v.restrict i m)
          ((K xi).restrict_mem hv i m) hr,
        support_shift lam hlam H hH K xi v hv hnv]
      exact Set.insert_subset_insert (v.scalarSupport_restrict_subset i m)

end Paper.TaggedSum
