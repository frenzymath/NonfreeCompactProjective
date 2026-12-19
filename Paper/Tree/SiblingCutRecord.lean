import Paper.Tree.Language

/-!
# The three sibling-fibre cases of Lemma 4

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- The three sibling-fibre cases of Lemma 4.14, p. 29, with at most one named
cut node. Case one uses the least strictly larger cut sibling. -/
def SiblingCutRecord {L : Set (Ordinal.{u})} {I : Tree L} (K : Set I.Node)
    (r : I.Node) (c : Fin 3) (p : Option K) : Prop :=
  (c = 0 ∧ ∃ hr : r ∈ K, p = some ⟨r, hr⟩) ∨
  (c = 1 ∧ r ∉ K ∧ ∃ d : K, p = some d ∧ r.SiblingLess d.val ∧
    ∀ y : K, r.SiblingLess y.val → y = d ∨ d.val.SiblingLess y.val) ∨
  (c = 2 ∧ p = none ∧ r ∉ K ∧ ∀ y : K, ¬ r.SiblingLess y.val)

end Paper.Tree
