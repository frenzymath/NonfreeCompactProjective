import Paper.Tree.Restriction

/-!
# Trees of ordinal-labelled nodes

This module formalizes the trees in Definition 3.3 of
`literature/nonfree_tree_algebra_lecture.pdf`, pages 11–12. A tree is a collection of the
existing raw nodes containing the root and closed under all total three-choice restrictions.
Its node type is the membership subtype, with the inherited sequence observations.
-/

namespace Paper

universe u

/-- A tree over `L`, as in Definition 3.3 of
`literature/nonfree_tree_algebra_lecture.pdf`, page 11. Its only closure condition is closure
under the total restrictions; raw prefixes remain lists and need not be nodes. -/
structure Tree (L : Set (Ordinal.{u})) : Type (u + 1) where
  /-- The collection of raw nodes in the tree (Definition 3.3, page 11). -/
  carrier : Set (RawNode L)
  /-- The root belongs to the collection (Definition 3.3, page 11). -/
  root_mem : RawNode.root ∈ carrier
  /-- The collection is closed under each total restriction (Definition 3.3, page 11). -/
  restrict_mem : ∀ ⦃v : RawNode L⦄, v ∈ carrier →
    ∀ (i : ℕ) (m : Fin 3), v.restrict i m ∈ carrier

/-- Regard a tree as its collection of raw nodes, as in Definition 3.3, page 11.
The two additional fields are propositions, so this coercion is injective. -/
instance treeSetLike {L : Set (Ordinal.{u})} : SetLike (Tree L) (RawNode L) where
  coe := Tree.carrier
  coe_injective := by
    intro I J h
    cases I
    cases J
    cases h
    rfl

/-- The nodes belonging to a tree, as a subtype of the raw nodes from Definition 3.3,
page 11 of `literature/nonfree_tree_algebra_lecture.pdf`. -/
abbrev Tree.Node {L : Set (Ordinal.{u})} (I : Tree L) : Type (u + 1) :=
  {v : RawNode L // v ∈ I}

/-- The root as a node of the chosen tree (Definition 3.3, page 11). -/
def Tree.root {L : Set (Ordinal.{u})} (I : Tree L) : I.Node :=
  ⟨.root, I.root_mem⟩

/-- The total restriction on the nodes of a chosen tree (Definition 3.3, page 11).
Membership of the result is exactly the tree's restriction-closure field. -/
def Tree.Node.restrict {L : Set (Ordinal.{u})} {I : Tree L} (v : I.Node)
    (i : ℕ) (m : Fin 3) : I.Node :=
  ⟨v.val.restrict i m, I.restrict_mem v.property i m⟩

/-- A tree node's ordinal length, inherited from its raw node (Definition 3.3, page 11). -/
abbrev Tree.Node.length {L : Set (Ordinal.{u})} {I : Tree L} (v : I.Node) : Ordinal.{u} :=
  v.val.length

/-- A tree node's tagged entry, inherited from its raw node (Definition 3.3, page 11). -/
abbrev Tree.Node.entry {L : Set (Ordinal.{u})} {I : Tree L} (v : I.Node) (i : ℕ) : RawEntry L :=
  v.val.entry i

/-- A tree node's raw prefix, still a list of entries (Definition 3.3, pages 11–12). -/
abbrev Tree.Node.rawPrefix {L : Set (Ordinal.{u})} {I : Tree L} (v : I.Node) (i : ℕ) :
    List (RawEntry L) :=
  v.val.rawPrefix i

end Paper
