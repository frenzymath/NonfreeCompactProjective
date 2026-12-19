import Mathlib.Order.Hom.Basic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Raw nodes for the tree construction

This module formalizes the raw sequence data in Definition 3.3 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 11–12.  The three node
constructors are kept separate from the later tree subset and its restriction
maps.  In particular, a finite raw prefix is represented as a list of tagged
entries and is not coerced to a node.
-/

universe u

namespace Paper

/-- The scalar subtype of a set `L` of ordinals. -/
abbrev Scalar (L : Set (Ordinal.{u})) : Type (u + 1) :=
  {a : Ordinal.{u} // a ∈ L}

/-- An increasing triple over `L`, represented by Mathlib's order embedding
from `Fin 3` into the scalar subtype. -/
abbrev Triple (L : Set (Ordinal.{u})) : Type (u + 1) :=
  OrderEmbedding (Fin 3) (Scalar L)

/-- A tagged entry of a raw node.  `none` is the missing-entry marker; the
`Sum` keeps triples and scalars disjoint even when their underlying data are
related. -/
abbrev RawEntry (L : Set (Ordinal.{u})) : Type (u + 1) :=
  Option (Triple L ⊕ Scalar L)

/-- The three raw node forms from Definition 3.3: the root, a finite list of
triples followed by one scalar, and a natural-number-indexed branch of
triples. -/
inductive RawNode (L : Set (Ordinal.{u})) : Type (u + 1)
  /-- The empty sequence `o`. -/
  | root
  /-- A finite sequence of triples followed by a final scalar. -/
  | terminal (triples : List (Triple L)) (scalar : Scalar L)
  /-- An infinite branch, indexed by the natural numbers. -/
  | branch (triples : ℕ → Triple L)

/-- The ordinal length of a raw node: zero for the root, one plus the number
of triples for a terminal node, and `omega` for a branch. -/
def RawNode.length {L : Set (Ordinal.{u})} : RawNode L → Ordinal.{u}
  | .root => 0
  | .terminal triples _ => ↑(triples.length + 1)
  | .branch _ => Ordinal.omega0

/-- The tagged entry at a natural-number position.  A terminal node has its
triples first, its final scalar at the next position, and missing entries
thereafter; a branch has a triple at every position. -/
def RawNode.entry {L : Set (Ordinal.{u})} (v : RawNode L) (i : ℕ) : RawEntry L :=
  match v with
  | .root => none
  | .terminal triples scalar =>
      if h : i < triples.length then
        some (Sum.inl (triples.get ⟨i, h⟩))
      else if i = triples.length then
        some (Sum.inr scalar)
      else
        none
  | .branch triples => some (Sum.inl (triples i))

/-- The finite raw prefix at position `i`, formed by truncating the tagged
sequence of a node to its first `i` entries.  For a branch, `List.ofFn` supplies
exactly the first `i` indexed triples. -/
def RawNode.rawPrefix {L : Set (Ordinal.{u})} (v : RawNode L) (i : ℕ) : List (RawEntry L) :=
  match v with
  | .root => []
  | .terminal triples scalar =>
      ((triples.map (fun t => some (Sum.inl t))) ++
        [some (Sum.inr scalar)]).take i
  | .branch triples =>
      List.ofFn (fun j : Fin i => some (Sum.inl (triples j)))

end Paper

