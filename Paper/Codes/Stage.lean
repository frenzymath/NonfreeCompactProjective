import Paper.Codes.Basic
import Paper.Codes.StageTreeParameters
import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.TermCountable
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort

/-!
# Stage codes for an insertion chain

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 7.11 and its
following explanation, pp. 49–50. The alphabet records a finite Boolean term
and the ordered piece/copy pairs. The stage is a node argument, never part of
the symbol. `StageCodeAssignment` packages the choices in this definition,
including their equations; ordinary representability is Proposition 7.14.

The construction is parameterized by the node names and their interpretations
in the factors. Thus it can be used with any initial segment or restart and
with the literal tagged stationary sum. The latter's marker and tagging maps
are defined here using the existing first-coordinate shift.
-/

universe u v w x

namespace Paper

/-- The distinct piece numbers in increasing order, Definition 7.11, p. 49.
Repeated pairs and repeated piece numbers remain in `p`; only this auxiliary
list discards repetitions. Empty lists of new inputs are allowed. -/
def stageCodePieces {s : ℕ} (p : Fin s → ℕ × ℕ) : List ℕ :=
  (Finset.univ.image fun j ↦ (p j).1).sort

/-- The alphabet of Definition 7.11, pp. 49–50. The three constructors are
disjoint, even if the original alphabet already has symbols with these names.
An insertion symbol records the ordered old/new slots as well as the term
and ordered piece/copy pairs; it carries no ordinal stage index. -/
inductive StageCodeSymbol (A : CodeAlphabet.{u}) : Type u
  /-- A symbol of the original alphabet, retaining its original arity. -/
  | original (symbol : A.Symbol)
  /-- The fresh unary wrapper for every initial code. -/
  | base
  /-- The symbol `S_{Φ,p}` with `r` old slots and `s` new slots. -/
  | insertion (r s : ℕ) (term : BooleanTerm (Fin r ⊕ Fin s))
      (pairs : Fin s → ℕ × ℕ)
  deriving Countable

/-- Arities in Definition 7.11, p. 49. An insertion receives its marker first,
then `r` old codes, one code for each distinct piece in increasing order,
and finally the `s` tagged generator nodes in their original input order. -/
def StageCodeSymbol.arity (A : CodeAlphabet.{u}) : StageCodeSymbol A → ℕ
  | .original symbol => A.arity symbol
  | .base => 1
  | .insertion r s _ pairs => 1 + (r + ((stageCodePieces pairs).length + s))

/-- The countable enlarged alphabet of Definition 7.11, pp. 49–50.
Countability follows from the existing countable original alphabet, finite
Boolean syntax and finite lists of pairs of natural numbers. -/
def stageCodeAlphabet (A : CodeAlphabet.{u}) : CodeAlphabet.{u} where
  Symbol := StageCodeSymbol A
  countable_symbol := inferInstance
  arity := StageCodeSymbol.arity A

/-- Include an old finite code in the enlarged alphabet and node set without
changing its syntax, Definition 7.11, pp. 49–50. The map `includeNode` is the
inclusion of the original tagged sum when used for the source construction. -/
def stageCodeInclude {A : CodeAlphabet.{u}} {J₀ : Type v} {J : Type w}
    (includeNode : J₀ → J) : FiniteCode A J₀ → FiniteCode (stageCodeAlphabet A) J
  | .var j => .node (includeNode j)
  | .func symbol inputs =>
      .func ⟨.original symbol.val, symbol.property⟩
        (fun i ↦ stageCodeInclude includeNode (inputs i))

/-- Wrap an initial code in the fresh unary `Base`, Definition 7.11, p. 49.
The original code is read by its original rule inside this wrapper. -/
def stageCodeBase {A : CodeAlphabet.{u}} {J₀ : Type v} {J : Type w}
    (includeNode : J₀ → J) (code : FiniteCode A J₀) :
    FiniteCode (stageCodeAlphabet A) J :=
  .app .base (fun _ ↦ stageCodeInclude includeNode code)

/-- The displayed `S_{Φ,p}` application of Definition 7.11, p. 49. The ordered
argument blocks are marker, old codes, distinct-piece codes, generator nodes.
In particular equal marker and generator nodes still occupy different slots. -/
def stageCodeInsertion {A : CodeAlphabet.{u}} {J : Type v} {r s : ℕ}
    (term : BooleanTerm (Fin r ⊕ Fin s)) (pairs : Fin s → ℕ × ℕ) (marker : J)
    (old : Fin r → FiniteCode (stageCodeAlphabet A) J)
    (pieces : Fin (stageCodePieces pairs).length → FiniteCode (stageCodeAlphabet A) J)
    (nodes : Fin s → J) : FiniteCode (stageCodeAlphabet A) J :=
  .app (.insertion r s term pairs)
    (Fin.append (fun _ : Fin 1 ↦ .node marker)
      (Fin.append old (Fin.append pieces (fun j ↦ .node (nodes j)))))

/-- Dense-stage transport for code retention in Definition 7.11, p. 49.
Membership in the target dense algebra is precisely `embedding_dense`. -/
def InsertionChain.codeDenseMap {F : TestFamily.{u}} (C : InsertionChain F)
    {α β : InsertionChainIndex F} (h : α ≤ β) : (C.stage α).dense → (C.stage β).dense :=
  fun a ↦ ⟨C.embedding h a.val, C.embedding_dense h a.val a.property⟩

/-- The insertion maps and named node generators used by Definition 7.11,
pp. 49–50. The maps to `J` are instantiated by literal tagged nodes and markers
for the paper's trees. Keeping them as parameters makes the code construction
usable for every initial segment and restart.

The two agreement fields spell out what it means that the chosen insertion
uses the chain's old dense algebra and specified copied generators. These
agreements are implicit in the paper but absent from the current generic
`InsertionChainStep` record; they are stated explicitly here.
-/
structure StageCodeParameters {F : TestFamily.{u}} (C : InsertionChain F) (J : Type v) where
  /-- The generator nodes of the tree factor used at each stage. -/
  Node : F.Index → Type w
  /-- Interpretation of a node as its specified factor generator. -/
  generator : ∀ α, Node α → F.E α
  /-- These node generators are exactly the specified generators. -/
  generator_range : ∀ α, Set.range (generator α) = F.generators α
  /-- The stage-marker node `t_α` in the enlarged tagged sum. -/
  marker : F.Index → J
  /-- The image `η♯` of a factor node in its tagged summand. -/
  taggedNode : ∀ α, Node α → J
  /-- The insertion uses the designated old dense algebra. -/
  oldDense_eq : ∀ α, (C.successor α).parameters.oldDense = (C.stage (α : _)).dense
  /-- The insertion uses the specified copied node generators. -/
  generators_eq : ∀ α, (C.successor α).parameters.generators = F.GGenerators α

/-- A chosen finite description of a new successor element in Definition 7.11,
p. 49. Piece labels range over the actual chosen family, and copy labels are
natural numbers. Repeated inputs, labels, copies and nodes are permitted. -/
structure StageCodeDescription {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} (P : StageCodeParameters.{u, v, w} C J) (α : F.Index) where
  /-- The number of old inputs. -/
  oldCount : ℕ
  /-- The number of new inputs. -/
  newCount : ℕ
  /-- The recorded Boolean term `Φ`, with its ordered input positions. -/
  term : BooleanTerm (Fin oldCount ⊕ Fin newCount)
  /-- The old dense-algebra inputs. -/
  old : Fin oldCount → (C.stage (α : InsertionChainIndex F)).dense
  /-- The piece number `n_j` of each new input. -/
  label : Fin newCount → (C.successor α).parameters.labels
  /-- The copy number `m_j` of each new input. -/
  copy : Fin newCount → ℕ
  /-- The generator node `η_j` of each new input. -/
  node : Fin newCount → P.Node α

/-- The ordered pair list `p = ((n_j,m_j))` in Definition 7.11, p. 49. -/
def StageCodeDescription.pairs {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {α : F.Index} (D : StageCodeDescription P α) :
    Fin D.newCount → ℕ × ℕ :=
  fun j ↦ ((D.label j).val, D.copy j)

/-- A selected number really is an available piece label.

Source: Definition 7.11, p. 49.
Proof: each member of the sorted image equals the first coordinate of one
recorded pair, hence equals the value of a label from the chosen family.
-/
theorem StageCodeDescription.piece_mem {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} {P : StageCodeParameters.{u, v, w} C J} {α : F.Index}
    (D : StageCodeDescription P α) (i : Fin (stageCodePieces D.pairs).length) :
    (stageCodePieces D.pairs).get i ∈ (C.successor α).parameters.labels := by
  have hi := List.get_mem (stageCodePieces D.pairs) i
  simp only [stageCodePieces, Finset.mem_sort, Finset.mem_image, Finset.mem_univ,
    true_and] at hi
  obtain ⟨j, hj⟩ := hi
  exact hj ▸ (D.label j).property

/-- The `i`-th distinct piece label, in increasing order, Definition 7.11, p. 49. -/
def StageCodeDescription.pieceLabel {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} {P : StageCodeParameters.{u, v, w} C J} {α : F.Index}
    (D : StageCodeDescription P α) (i : Fin (stageCodePieces D.pairs).length) :
    (C.successor α).parameters.labels :=
  ⟨(stageCodePieces D.pairs).get i, D.piece_mem i⟩

/-- A selected piece belongs to the old designated dense algebra.

Source: Definitions 7.1 and 7.11, pp. 43 and 49.
Proof: the insertion's `pieces_mem` field gives membership in its old dense
algebra, and `oldDense_eq` identifies that algebra with the chain's one.
-/
theorem StageCodeDescription.piece_dense {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} {P : StageCodeParameters.{u, v, w} C J} {α : F.Index}
    (D : StageCodeDescription P α) (i : Fin (stageCodePieces D.pairs).length) :
    (C.successor α).parameters.pieces (D.pieceLabel i) ∈ (C.stage (α : _)).dense := by
  rw [← P.oldDense_eq α]
  exact (C.successor α).parameters.pieces_mem _

/-- The old dense element `a_i` for a selected piece, Definition 7.11, p. 49. -/
def StageCodeDescription.piece {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {α : F.Index} (D : StageCodeDescription P α)
    (i : Fin (stageCodePieces D.pairs).length) : (C.stage (α : _)).dense :=
  ⟨(C.successor α).parameters.pieces (D.pieceLabel i), D.piece_dense i⟩

/-- Evaluate the recorded term at the actual insertion inputs of Definition
7.11, p. 49: old inputs and `a_{n_j} ∧ x_{η_j}^{(m_j)}`. The equality identifying
the successor carrier is used only to transport this literal value. -/
noncomputable def StageCodeDescription.value {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} {P : StageCodeParameters.{u, v, w} C J} {α : F.Index}
    (D : StageCodeDescription P α) : (C.stage (InsertionChainIndex.succ F α)).Carrier :=
  let step := C.successor α
  let I := booleanInsertion step.parameters
  step.stage_eq.symm ▸ D.term.eval (Sum.elim
    (fun i ↦ I.old (D.old i).val)
    (fun j ↦ I.old (step.parameters.pieces (D.label j)) ⊓
      I.inserted (F.copyInclusion α (D.copy j) (P.generator α (D.node j)))))

/-- Turn a chosen successor description into the displayed stage code,
Definition 7.11, p. 49. The function `oldCode` is the single previously chosen
code assignment, so the whole earlier code is retained inside each input. -/
def StageCodeDescription.code {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {α : F.Index} (D : StageCodeDescription P α)
    {A : CodeAlphabet.{x}}
    (oldCode : (C.stage (α : _)).dense → FiniteCode (stageCodeAlphabet A) J) :
    FiniteCode (stageCodeAlphabet A) J :=
  stageCodeInsertion D.term D.pairs (P.marker α)
    (fun i ↦ oldCode (D.old i)) (fun i ↦ oldCode (D.piece i))
    (fun j ↦ P.taggedNode α (D.node j))

/-- All the choices and exact code equations of Definition 7.11, pp. 49–50,
for the interval of stages `ζ ≤ β ≤ δ`. This is a structure of chosen data,
just as `InsertionChain` is: no representation or existence theorem is assumed
as a field. Proposition 7.14 asserts ordinary representability for these codes.

At the initial stage each code is wrapped once in `Base`. Every embedding
retains the chosen code; this includes old successor elements, zero insertions,
and elements carried into a limit. For each genuinely new successor element,
one description is chosen, its term evaluates to that element, and its code is
exactly the displayed `S_{Φ,p}` application. The inequality bounds permit both
initial segments (`ζ = 0`) and restarted chains (`ζ` arbitrary).
-/
structure StageCodeAssignment {F : TestFamily.{u}} (C : InsertionChain F) {J : Type v}
    (P : StageCodeParameters.{u, v, w} C J) (A : CodeAlphabet.{x}) {J₀ : Type*}
    (includeNode : J₀ → J) (ζ δ : InsertionChainIndex F) (hζδ : ζ ≤ δ)
    (initialCode : (C.stage ζ).dense → FiniteCode A J₀) where
  /-- One finite code per dense element at each stage in the interval. -/
  code : ∀ β, ζ ≤ β → β ≤ δ →
    (C.stage β).dense → FiniteCode (stageCodeAlphabet A) J
  /-- Every initial code is wrapped in the fresh unary symbol. -/
  base_code : ∀ a, code ζ le_rfl hζδ a = stageCodeBase includeNode (initialCode a)
  /-- Old elements keep their code under every compatible stage embedding. -/
  retain : ∀ α β (hζα : ζ ≤ α) (hαβ : α ≤ β) (hβδ : β ≤ δ) (a : (C.stage α).dense),
    code β (hζα.trans hαβ) hβδ (C.codeDenseMap hαβ a) =
      code α hζα (hαβ.trans hβδ) a
  /-- A finite description is chosen for each element outside the old image. -/
  description : ∀ (α : F.Index) (_hζα : ζ ≤ (α : InsertionChainIndex F))
    (_hαδ : InsertionChainIndex.succ F α ≤ δ)
    (a : (C.stage (InsertionChainIndex.succ F α)).dense),
    (¬ ∃ b : (C.stage (α : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) b = a) →
    StageCodeDescription P α
  /-- The chosen description gives exactly the element being coded. -/
  description_value : ∀ α hζα hαδ a hnew,
    (description α hζα hαδ a hnew).value = a.val
  /-- A new element receives exactly the code of its chosen description. -/
  successor_code : ∀ α hζα hαδ a hnew,
    code (InsertionChainIndex.succ F α)
      (hζα.trans (Order.le_succ (α : InsertionChainIndex F))) hαδ a =
      (description α hζα hαδ a hnew).code
        (code (α : InsertionChainIndex F) hζα
          ((Order.le_succ (α : InsertionChainIndex F)).trans hαδ))

end Paper
