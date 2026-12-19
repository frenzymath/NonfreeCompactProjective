import Paper.Tree.Language

/-!
# Normalized restriction values and primitive binary tests

Source: Definitions 3.5–3.6, pp. 12–13, and Lemma 4.14, pp. 29–30,
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- `none` denotes the node itself; `some (i,m)` denotes one total restriction.
Source: the term-normalization paragraph following Definition 3.6, p. 13. -/
abbrev RestrictionIndex := Option (ℕ × Fin 3)

/-- Interpret a normalized restriction index on a node. -/
def Node.restrictionValue {L : Set (Ordinal.{u})} {I : Tree L} (w : I.Node) :
    RestrictionIndex → I.Node
  | none => w
  | some (i, m) => w.restrict i m

/-- The binary primitive tests needed after eliminating successor by restriction and
equality. Level tests are determined by lengths.
Source: Definition 3.5, p. 12, and the atomic checks of Lemma 4.14, pp. 29–30. -/
inductive PrimitiveTest
  | equal
  | initialSegment
  | equalPrefix (i : ℕ)
  | siblingLess

/-- Interpret a primitive test on two nodes of one tree. -/
def PrimitiveTest.Holds {L : Set (Ordinal.{u})} {I : Tree L} :
    PrimitiveTest → I.Node → I.Node → Prop
  | .equal, x, y => x = y
  | .initialSegment, x, y => x.IsInitialSegment y
  | .equalPrefix i, x, y => Node.EqualPrefix i x y
  | .siblingLess, x, y => x.SiblingLess y

end Paper.Tree
