import Paper.Tree.Cells

/-!
# Prepared signed cells

Source: Definition 6.15, page 41 of `literature/nonfree_tree_algebra_lecture.pdf`.

Preparation is a condition on the finite signed support from Definition 3.13. It bounds the
lengths of finite support nodes, distinguishes the raw prefixes of distinct support branches,
and records all three restrictions below a common positive cutoff. It does not assert that
the associated Boolean cell is nonzero.
-/

namespace Paper

universe u

/-- A signed cell is prepared at `k` when its support satisfies the three conditions of
Definition 6.15, p. 41 of `literature/nonfree_tree_algebra_lecture.pdf`.

`Disjoint P N` records the signed-cell domain condition of Definition 3.13, and `1 ≤ k` is
the cutoff convention in Definition 6.15. Finite nodes are selected by length below `omega`;
branches have length exactly `omega`. The prefix and restriction requirements apply to all
support branches, including negative ones. Prefixes are compared as raw lists, and the
recorded restriction levels are exactly `i < k`. No condition is imposed on the signs of
those restrictions or on whether `I.signedCell P N` is zero.
-/
def Tree.IsPrepared {L : Set (Ordinal.{u})} (I : Tree L)
    (P N : Finset I.Node) (k : ℕ) : Prop :=
  let S := I.cellSupport P N
  Disjoint P N ∧ 1 ≤ k ∧
    (∀ v ∈ S, v.length < Ordinal.omega0 → v.length ≤ (k : Ordinal.{u})) ∧
    (∀ η ∈ S, η.length = Ordinal.omega0 →
      ∀ ζ ∈ S, ζ.length = Ordinal.omega0 →
        η ≠ ζ → η.rawPrefix k ≠ ζ.rawPrefix k) ∧
    (∀ η ∈ S, η.length = Ordinal.omega0 →
      ∀ i : ℕ, i < k → ∀ m : Fin 3, η.restrict i m ∈ S)

end Paper
