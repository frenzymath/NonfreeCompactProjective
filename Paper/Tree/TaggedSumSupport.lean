import Paper.Tree.TaggedSumValidity

/-!
# Tagged-sum tree packaging and support data

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pp. 26–27.
The carrier and all support data are explicit. Only the proofs of root membership and
restriction closure come from the named `construction_validity` theorem. Support is the
existential graph of the tag and unshifted scalar labels of a displayed nonroot member.
-/

noncomputable section

universe u

namespace Paper

/-- All scalar labels of a raw node, including every entry of every triple.
This reads the unshifted node for the support in Definition 4.11, pp. 26–27 of
`literature/nonfree_tree_algebra_lecture.pdf`. The root has no labels. -/
def RawNode.scalarSupport {L : Set (Ordinal.{u})} : RawNode L → Set (Ordinal.{u})
  | .root => ∅
  | .terminal triples scalar =>
      {scalar.val} ∪ {a | ∃ t ∈ triples, ∃ m : Fin 3, (t m).val = a}
  | .branch f => {a | ∃ n : ℕ, ∃ m : Fin 3, (f n m).val = a}

namespace TaggedSum

/-- Package the literal common-root carrier as a tree, as in Definition 4.11,
pp. 26–27 of `literature/nonfree_tree_algebra_lecture.pdf`.
Only the root and closure proofs come from `construction_validity`; the carrier
data are the explicit shifted-node comprehension already defined in `carrier`. -/
def tree (lam : Ordinal.{u}) (hlam : 0 < lam)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam)
    (K : H → Tree (Set.Iio lam)) : Tree (labels lam H) where
  carrier := carrier lam H K
  root_mem := (construction_validity lam hlam H hH K).2.2.2.1
  restrict_mem := (construction_validity lam hlam H hH K).2.2.2.2

/-- Support in the common-root sum, read from the tag and unshifted labels.
Source: Definition 4.11, p. 27 of `literature/nonfree_tree_algebra_lecture.pdf`.

The root's support is explicitly empty. For a displayed nonroot member the
representation is unique by `construction_validity`, so the existential graph
below contains exactly the tag and the scalars of that unshifted member.
The predicate is defined on ambient raw nodes; it is used on members of `tree`. -/
def support (lam : Ordinal.{u}) (H : Set (Ordinal.{u}))
    (K : H → Tree (Set.Iio lam)) (w : RawNode (labels lam H)) : Set (Ordinal.{u}) :=
  {a | w ≠ .root ∧ ∃ xi : H, ∃ v : RawNode (Set.Iio lam),
    v ∈ K xi ∧ v ≠ .root ∧ shift lam H xi v = w ∧
      a ∈ insert xi.val v.scalarSupport}

end TaggedSum

end Paper
