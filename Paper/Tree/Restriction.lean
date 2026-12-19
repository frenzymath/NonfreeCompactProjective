import Paper.Tree.NodeData

/-!
# Total restrictions of raw nodes

This module formalizes the restriction maps in Definition 3.3 of
`literature/nonfree_tree_algebra_lecture.pdf`, page 11.  Restrictions are
defined on the whole raw-node carrier; closure under them is imposed later
when a tree is selected.
-/

namespace Paper

universe u

/--
The total restriction `Res_i^m` from Definition 3.3.

At a triple in position `i`, it keeps the preceding triples and terminates
with the `m`-th scalar of that triple.  At a scalar or a missing position it
returns the original node.  The branch case is always a finite terminal node,
with its first `i` triples followed by the selected scalar.

Source: Definition 3.3 of `literature/nonfree_tree_algebra_lecture.pdf`,
page 11.
-/
def RawNode.restrict {L : Set (Ordinal.{u})} (v : RawNode L) (i : ℕ) (m : Fin 3) : RawNode L :=
  match v with
  | .root => .root
  | .terminal triples scalar =>
      if h : i < triples.length then
        .terminal (triples.take i) ((triples.get ⟨i, h⟩) m)
      else
        .terminal triples scalar
  | .branch triples =>
      .terminal (List.ofFn (fun j : Fin i => triples j)) (triples i m)

end Paper
