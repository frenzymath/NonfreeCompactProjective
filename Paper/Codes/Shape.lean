import Paper.Codes.Basic

/-! # Shapes and parameter lists

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Definition 3.19,
§3.6, p. 18 of `literature/nonfree_tree_algebra_lecture.pdf`.

The shape of a code retains its alphabet symbols and replaces every node by the
single constructor `FiniteCodeShape.slot`.  A parameter filling has one entry
for each such slot.  For a countable code the fillings are kept in the original
pair and `Nat` order; this block representation also records the order type of
the slots without silently identifying a finite block with an infinite one.
For a tuple, `Code.jointParameterList` keeps these ordered blocks in tuple order.
-/

universe u v

namespace Paper

/-- The shape of a finite code: a slot, or an alphabet symbol applied to
ordered subshapes.  The function-symbol subtype retains the arity proof from
`CodeAlphabet.language`, so no casts or identifications of symbols are made. -/
inductive FiniteCodeShape (A : CodeAlphabet.{u}) : Type u
  /-- The slot left by one occurrence of a node. -/
  | slot
  /-- Application of a symbol to ordered subshapes. -/
  | app {n : ℕ} (s : A.language.Functions n)
      (inputs : Fin n → FiniteCodeShape A)

/-- The shape of a countable code, retaining the ordered sequence of pairs of
finite shapes. -/
structure CountableCodeShape (A : CodeAlphabet.{u}) where
  /-- The pair of finite shapes at each natural-number index. -/
  pairs : ℕ → FiniteCodeShape A × FiniteCodeShape A

/-- The two possible outer shapes of a code. -/
inductive CodeShape (A : CodeAlphabet.{u}) : Type u
  /-- A finite-code shape. -/
  | finite (shape : FiniteCodeShape A)
  /-- A countable-code shape. -/
  | countable (shape : CountableCodeShape A)

/-- The ordered node slots of a finite shape are filled recursively.  At an
application, the function indexed by `Fin n` preserves the input order. -/
def FiniteCodeShape.ParameterList (shape : FiniteCodeShape A) (J : Type v) : Type v :=
  match shape with
  | .slot => J
  | .app _ inputs => ∀ i, ParameterList (inputs i) J

/-- The ordered node slots of a countable shape are filled pair by pair and in
increasing `Nat` order. -/
def CountableCodeShape.ParameterList (shape : CountableCodeShape A) (J : Type v) : Type v :=
  ∀ n, FiniteCodeShape.ParameterList (shape.pairs n).1 J ×
    FiniteCodeShape.ParameterList (shape.pairs n).2 J

/-- The parameter-list type attached to either kind of code shape. -/
def CodeShape.ParameterList (shape : CodeShape A) (J : Type v) : Type v :=
  match shape with
  | .finite shape => FiniteCodeShape.ParameterList shape J
  | .countable shape => CountableCodeShape.ParameterList shape J

/-- Replace every node in a finite code by the slot constructor. -/
def FiniteCode.shape (code : FiniteCode A J) : FiniteCodeShape A :=
  match code with
  | .var _ => .slot
  | .func s inputs => .app s (fun i => FiniteCode.shape (inputs i))

/-- The nodes occurring in a finite code, in the left-to-right order prescribed
by its shape.  The result is indexed by that shape, so repeated occurrences
remain separate entries even when their values are equal. -/
def FiniteCode.parameterList (code : FiniteCode A J) :
    FiniteCodeShape.ParameterList code.shape J :=
  match code with
  | .var j => by simpa [FiniteCode.shape, FiniteCodeShape.ParameterList] using j
  | .func _ inputs => fun i => FiniteCode.parameterList (inputs i)

/-- Replace every node in a countable code by a slot, preserving the pair and
index order. -/
def CountableCode.shape (code : CountableCode A J) : CountableCodeShape A where
  pairs n := ((code.pairs n).1.shape, (code.pairs n).2.shape)

/-- The parameter lists of a countable code, with one ordered pair of finite
parameter lists at every natural-number index. -/
def CountableCode.parameterList (code : CountableCode A J) :
    CountableCodeShape.ParameterList code.shape J :=
  fun n =>
    (FiniteCode.parameterList (code.pairs n).1, FiniteCode.parameterList (code.pairs n).2)

/-- Replace every node in a code by a slot, retaining its outer finite or
countable form. -/
def Code.shape (code : Code A J) : CodeShape A :=
  match code with
  | .finite code => .finite code.shape
  | .countable code => .countable code.shape

/-- The parameter list attached to a code's shape.  For finite codes this is a
left-to-right filling of the slots; for countable codes it is the ordered
sequence of ordered pairs of finite fillings. -/
def Code.parameterList (code : Code A J) : CodeShape.ParameterList code.shape J :=
  match code with
  | .finite code => by
      simpa [Code.shape, CodeShape.ParameterList] using FiniteCode.parameterList code
  | .countable code => by
      simpa [Code.shape, CodeShape.ParameterList] using CountableCode.parameterList code

/-- An existentially packaged shape and its filling, used for a tuple whose
entries need not have the same shape. -/
abbrev CodeParameterBlock (A : CodeAlphabet.{u}) (J : Type v) : Type (max u v) :=
  Σ shape : CodeShape A, CodeShape.ParameterList shape J

/-- The joint parameter list of a tuple of codes.  Each block contains all
slots of one code in its reading order, and the outer list concatenates these
blocks in tuple order; repetitions of a node are retained in their separate
slots. -/
def Code.jointParameterList (codes : List (Code A J)) : List (CodeParameterBlock A J) :=
  codes.map fun code => ⟨code.shape, code.parameterList⟩

end Paper
