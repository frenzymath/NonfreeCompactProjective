import Paper.Codes.Shape
import Paper.Tree.QuantifierFreeType

namespace Paper

universe u v

/-! Similarity of tuples of codes, Definition 3.20 (p. 18). -/

/-- A canonical address for a slot in either a finite or countable code, as in
Definition 3.20 (p. 18).  The first component is the sequence index (and is
required to be zero for finite shapes), the Boolean chooses the first or second
member of a countable pair, and the final list is an application path. -/
abbrev CodeShape.Address := Nat × Bool × List Nat

/-- Evaluate a finite-shape slot path from Definition 3.19 (p. 18). -/
def FiniteCodeShape.parameterAt (shape : FiniteCodeShape A)
    (params : FiniteCodeShape.ParameterList shape J) : List Nat → Option J :=
  match shape with
  | .slot => fun path =>
      match path with
      | [] => some params
      | _ => none
  | .app (n := n) _ inputs => fun path =>
      match path with
      | i :: rest =>
          if h : i < n then
            FiniteCodeShape.parameterAt (inputs ⟨i, h⟩) (params ⟨i, h⟩) rest
          else none
      | [] => none

/-- Evaluate a countable-shape address from Definition 3.19 (p. 18). -/
def CountableCodeShape.parameterAt (shape : CountableCodeShape A)
    (params : CountableCodeShape.ParameterList shape J) : CodeShape.Address → Option J :=
  fun address =>
    match address with
    | (n, false, path) =>
        FiniteCodeShape.parameterAt (shape.pairs n).1 (params n).1 path
    | (n, true, path) =>
        FiniteCodeShape.parameterAt (shape.pairs n).2 (params n).2 path

/-- Evaluate a canonical address in either outer code shape from Definitions
3.19–3.20 (pp. 18–19). -/
def CodeShape.parameterAt (shape : CodeShape A)
    (params : CodeShape.ParameterList shape J) : CodeShape.Address → Option J :=
  fun address =>
    match shape with
    | .finite finiteShape =>
        match address with
        | (n, false, path) =>
            if _h : n = 0 then
              FiniteCodeShape.parameterAt finiteShape params path
            else none
        | (_, true, _) => none
    | .countable countableShape =>
        CountableCodeShape.parameterAt countableShape params address

/-- The node occupying a canonical code address, with the root used for the
padding addresses that do not denote slots of a finite shape (Definitions
3.19–3.20, pp. 18–19). -/
def Code.parameterAt {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} (code : Code A I.Node)
    (address : CodeShape.Address) : I.Node :=
  (match CodeShape.parameterAt code.shape code.parameterList address with
   | some node => node
   | none => I.root)

/-- The canonical joint tuple of node parameters for a tuple indexed by `Fin n`
(Definition 3.19, p. 18).
The extra addresses which do not belong to finite shapes are all sent to the
root; these padding variables add no information, since the root is already a
constant of the tree language. -/
def Code.jointParameterValues {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {n : Nat} (codes : Fin n → Code A I.Node) :
    Fin n × CodeShape.Address → I.Node :=
  fun p => (codes p.1).parameterAt p.2

/-- Similarity for tuples with a common finite index (Definition 3.20, p. 18).
Equal shapes are checked
position by position, and the qftp records of the joint parameter values agree
with no named parameters. -/
def CodeTupleSimilarFin {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {n : Nat}
    (codes codes' : Fin n → Code A I.Node) : Prop :=
  (∀ i, (codes i).shape = (codes' i).shape) ∧
    Tree.qftp (Code.jointParameterValues codes) =
      Tree.qftp (Code.jointParameterValues codes')

/-- Similarity of two finite tuples of codes over the same tree (Definition 3.20,
p. 18).  The witness
of equal lengths is used to put both joint parameter lists on one common slot
index, after which `CodeTupleSimilarFin` is the paper's three-part condition. -/
def CodeTuplesSimilar {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}}
    (codes codes' : List (Code A I.Node)) : Prop :=
  ∃ h : codes.length = codes'.length,
    CodeTupleSimilarFin
      (fun i => codes.get i)
      (fun i => codes'.get (Fin.cast h i))

end Paper
