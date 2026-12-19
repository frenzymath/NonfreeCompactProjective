import Mathlib.ModelTheory.Basic
import Paper.Tree.Basic

/-!
# The common language of trees

This module formalizes Definition 3.5 and the arity discussion after Definition 3.6 of
`literature/nonfree_tree_algebra_lecture.pdf`, pages 12–13. The symbol families are independent
of the ordinal label set and the chosen tree, so the same syntax can be interpreted in different
trees. Logical equality is supplied by Mathlib's first-order syntax.
-/

namespace Paper

universe u

/-- The function symbols from Definition 3.5, page 12: a root constant and unary restrictions. -/
inductive Tree.FunctionSymbol : ℕ → Type
  /-- The root symbol, of arity zero (Definition 3.5, page 12). -/
  | root : Tree.FunctionSymbol 0
  /-- The restriction at level `i` with choice `m`, of arity one (Definition 3.5, page 12). -/
  | restrict (i : ℕ) (m : Fin 3) : Tree.FunctionSymbol 1

/-- The predicate symbols from Definition 3.5, page 12, indexed by their arities.
Equality of two terms is logical equality and is not an additional relation symbol. -/
inductive Tree.RelationSymbol : ℕ → Type
  /-- The unary predicate for finite level `n` (Definition 3.5, page 12). -/
  | finiteLevel (n : ℕ) : Tree.RelationSymbol 1
  /-- The unary predicate for level `omega` (Definition 3.5, page 12). -/
  | omegaLevel : Tree.RelationSymbol 1
  /-- The binary initial-segment predicate (Definition 3.5, page 12). -/
  | initialSegment : Tree.RelationSymbol 2
  /-- The binary equality of raw prefixes truncated at `i` (Definition 3.5, page 12). -/
  | equalPrefix (i : ℕ) : Tree.RelationSymbol 2
  /-- The binary sibling order (Definition 3.5, page 12). -/
  | siblingLess : Tree.RelationSymbol 2
  /-- The binary actual-triple successor predicate (Definition 3.5, page 12). -/
  | successor (i : ℕ) (m : Fin 3) : Tree.RelationSymbol 2

/-- The common first-order language of all the trees, from Definition 3.5, page 12.
Its only nonconstant functions are unary, and its relations have arity one or two. -/
def Tree.language : FirstOrder.Language.{0, 0} where
  Functions := Tree.FunctionSymbol
  Relations := Tree.RelationSymbol

/-- Initial-segment comparison from the paragraph before Definition 3.5, page 12.
The first node has no greater length and agrees with the second at every position it has. -/
def Tree.Node.IsInitialSegment {L : Set (Ordinal.{u})} {I : Tree L} (v w : I.Node) : Prop :=
  v.length ≤ w.length ∧ ∀ i : ℕ, (i : Ordinal.{u}) < v.length → v.entry i = w.entry i

/-- The truncated raw-prefix test `Eq_i` of Definition 3.5, page 12.
Equality compares the whole truncated lists, including their lengths and entry tags. -/
def Tree.Node.EqualPrefix {L : Set (Ordinal.{u})} {I : Tree L} (i : ℕ) (v w : I.Node) : Prop :=
  v.rawPrefix i = w.rawPrefix i

/-- The sibling order `v <_1 w` of Definition 3.5, page 12: equal finite positive lengths,
equal prefixes before the last position, and strictly increasing final scalars. -/
def Tree.Node.SiblingLess {L : Set (Ordinal.{u})} {I : Tree L} (v w : I.Node) : Prop :=
  ∃ n : ℕ, v.length = (n + 1 : ℕ) ∧ w.length = (n + 1 : ℕ) ∧
    v.rawPrefix n = w.rawPrefix n ∧
    ∃ a b : Scalar L, v.entry n = some (Sum.inr a) ∧
      w.entry n = some (Sum.inr b) ∧ a < b

/-- The predicate `Suc_i,m(v,w)` of Definition 3.5, page 12, in this argument order.
The second node must have an actual triple at `i`, and the first must be its chosen restriction.
The triple test excludes fixed points caused by scalar or missing positions. -/
def Tree.Node.IsSuccessor {L : Set (Ordinal.{u})} {I : Tree L} (i : ℕ) (m : Fin 3)
    (v w : I.Node) : Prop :=
  (∃ t : Triple L, w.entry i = some (Sum.inl t)) ∧ v = w.restrict i m

/-- Interpret Definition 3.5's common language on a tree's node subtype.
The root and restrictions are the existing tree operations. Relation arguments are ordered as
in the source: the first tuple entry is `v`, the second is `w`. This is the interpretation
described after Definition 3.6 on page 13. All interpretation data are explicit. -/
instance Tree.languageStructure {L : Set (Ordinal.{u})} (I : Tree L) :
    Tree.language.Structure I.Node where
  funMap {_} f :=
    match f with
    | .root => fun _ ↦ I.root
    | .restrict i m => fun args ↦ (args 0).restrict i m
  RelMap {_} r :=
    match r with
    | .finiteLevel n => fun args ↦ (args 0).length = (n : Ordinal.{u})
    | .omegaLevel => fun args ↦ (args 0).length = Ordinal.omega0
    | .initialSegment => fun args ↦ Tree.Node.IsInitialSegment (args 0) (args 1)
    | .equalPrefix i => fun args ↦ Tree.Node.EqualPrefix i (args 0) (args 1)
    | .siblingLess => fun args ↦ Tree.Node.SiblingLess (args 0) (args 1)
    | .successor i m => fun args ↦ Tree.Node.IsSuccessor i m (args 0) (args 1)

end Paper
