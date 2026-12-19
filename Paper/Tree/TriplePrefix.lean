import Paper.Tree.Basic

/-!
# The triple list strictly before a position, used to describe restrictions

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The triple list strictly before a position, used to describe restrictions.
Source: Definition 3.3, p. 11. It is literal prefix data, without proof choices. -/
def RawNode.triplePrefix {L : Set (Ordinal.{u})} (w : RawNode L) (i : ℕ) :
    List (Triple L) :=
  match w with
  | .root => []
  | .terminal ts _ => ts.take i
  | .branch f => List.ofFn (fun j : Fin i ↦ f j)

end Paper
