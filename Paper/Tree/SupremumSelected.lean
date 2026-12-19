import Paper.Tree.Basic

/-!
# Restriction closure of the supremum-selected tree

This module states the restriction-closure verification used immediately after
Definition 4.10 of `literature/nonfree_tree_algebra_lecture.pdf`, p. 26.  The
carrier is written independently of the stationary-family construction: the
allowed set of suprema is an arbitrary set `S` and the label bound is an
arbitrary ordinal `lambda`.
-/

universe u

namespace Paper

/-- The supremum of all entries of a natural-number-indexed family of triples.

The entries are read as ordinals after forgetting their membership proofs in
the label set.  This is the `sup_{n in Nat,m<3} a_{n,m}` appearing after
Definition 4.10 (p. 26) of `literature/nonfree_tree_algebra_lecture.pdf`.
-/
noncomputable def branchSup (f : ℕ → Triple (Set.Iio (lambda : Ordinal.{u}))) : Ordinal.{u} :=
  sSup (Set.range fun p : ℕ × Fin 3 => ((f p.1) p.2).val)

/-- The explicit membership predicate for the tree selected by `S` below
`lambda`.

Every root and every finite terminal node is included.  A branch is included
exactly when consecutive triples satisfy the displayed cross-position
inequality and the supremum of all its entries belongs to `S`.  The first two
inequalities inside each triple are already part of `Triple` (an order
embedding from `Fin 3`), so the additional condition below is precisely the
comparison of the third entry at one level with the first entry at the next.

Source: Definition 4.10 and the restriction-closure paragraph immediately
following it, p. 26 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/
def supremumSelectedCarrier (lambda : Ordinal.{u}) (S : Set (Ordinal.{u})) :
    Set (RawNode (Set.Iio lambda)) :=
  {v | match v with
    | .root => True
    | .terminal _ _ => True
    | .branch f =>
        (∀ n : ℕ, ((f n) 2).val < ((f (n + 1)) 0).val) ∧
          branchSup f ∈ S}

/-- The explicit carrier from `supremumSelectedCarrier` is a tree.

Source: Definition 4.10 and the first paragraph after it, p. 26 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof of the node: the root is included by definition and every restriction
fixes it.  For a finite node, restriction at a triple position keeps the
earlier triples and appends one scalar from the selected triple; all finite
nodes are included, while restriction at the final scalar or a missing
position fixes the node.  For an infinite selected branch, restriction at any
position produces a finite terminal node, which is included independently of
its supremum.  These cases exhaust the raw node constructors.  No stationarity,
disjointness, or cofinality property of `S` is used.
-/
theorem supremumSelectedCarrier_isTree (lambda : Ordinal.{u})
    (S : Set (Ordinal.{u})) :
    ∃ I : Tree (Set.Iio lambda),
      ∀ v, v ∈ (I : Set (RawNode (Set.Iio lambda))) ↔
        v ∈ supremumSelectedCarrier lambda S := by
  refine ⟨⟨supremumSelectedCarrier lambda S, trivial, ?_⟩, fun _ ↦ Iff.rfl⟩
  intro v _ i m
  cases v with
  | root => trivial
  | terminal triples scalar =>
      by_cases h : i < triples.length <;>
        simp [RawNode.restrict, h, supremumSelectedCarrier]
  | branch triples => trivial

/-- A chosen tree carrying the explicit supremum-selected collection.

This packages `supremumSelectedCarrier_isTree` for later constructions such as
Definition 4.10.  The choice is noncomputable because the tree property is a
proposition; its carrier is characterized by
`mem_supremumSelectedTree_iff`.
-/
noncomputable def supremumSelectedTree (lambda : Ordinal.{u})
    (S : Set (Ordinal.{u})) : Tree (Set.Iio lambda) :=
  Classical.choose (supremumSelectedCarrier_isTree lambda S)

/-- Membership in `supremumSelectedTree` is exactly the explicit predicate. -/
theorem mem_supremumSelectedTree_iff (lambda : Ordinal.{u})
    (S : Set (Ordinal.{u})) (v : RawNode (Set.Iio lambda)) :
    v ∈ (supremumSelectedTree lambda S : Set (RawNode (Set.Iio lambda))) ↔
      v ∈ supremumSelectedCarrier lambda S :=
  Classical.choose_spec (supremumSelectedCarrier_isTree lambda S) v

end Paper
