import Paper.Codes.StageOrigin
import Paper.Tree.CellTest
import Paper.Codes.SourceFactorComparison
import Paper.Codes.SourceSuccessorExpansion

/-!
# The local comparison at corresponding positive insertions

Source: the old-entry and new-copy paragraphs of Proposition 7.14, printed
p. 52, using Definition 7.11 and Lemma 7.13, pp. 49–51, of
`literature/nonfree_tree_algebra_lecture.pdf`.

All comparisons in the two predecessor algebras are explicit hypotheses.
Selecting the last stages and the well-founded induction are handled outside
this module. No initial representation or induction hypothesis at either
successor stage is assumed here.
-/

namespace Paper.StageCodeAssignment

universe u x y

/-- A paired successor comparison follows from the comparisons of its old
inputs, provided the positions that are genuinely new agree.

Source: Proposition 7.14, printed p. 52, second half of its proof, using
Definition 7.11, pp. 49–50, Lemma 7.13, p. 51, Lemma 3.8, p. 14, and the
tree-cell test, Lemma 3.14, pp. 16–17.

Proof: choose a predecessor preimage at each old position and the assignment's
description at each new position. The common old/new partition ensures the
same choice of kind at corresponding positions. At each new position the
successor-code equation makes the outer symbol an insertion symbol. Equal
shapes imply equality of its old and new arities, its Boolean term, and its
ordered list of piece/copy pairs. In particular the sorted distinct-piece
lists coincide, retaining the positions of repetitions in the new lists.
The description-value equations identify the values of these inputs with the
recorded insertion terms. Substitute these terms into the tested Boolean
term. Retain all old positions, concatenate all old blocks of descriptions,
and concatenate all new blocks of descriptions. Both sides now evaluate the
same Boolean syntax, on the same ordered old/new slots and piece/copy labels.

Append the piece inputs from all the descriptions to the old list. The code
at a retained old position is unchanged by retention; a description's old
and piece codes are literal subcodes at the same paths on both sides. Equal
shapes give equal subcode shapes. A parameter at a valid subcode address is
the parameter at that path prefixed by its enclosing input path. Padding
addresses have value the root on both sides; their type adds no information
because root is a constant of the tree language. Restrict the original joint
type to the prefixed valid addresses by Lemma 3.8. This proves similarity of
the concatenated old-and-piece tuples, including every repeated occurrence.

There is a new position, so its predecessor preimage does not exist. A zero
insertion would give such a preimage, so the first insertion is positive.
The common partition gives a new position and positivity on the second side
as well. Apply Lemma 7.13 to the common expanded term in each insertion.
The hypothesis `hold` transfers every Boolean zero test of the concatenated
old-and-piece lists. Consequently it transfers the off-piece test, whose
pieces are the finite join of the selected labels, and each signed old
rectangle entry. Equality of natural piece labels is equivalent to equality
of the corresponding actual labels because labels are subtypes of naturals;
thus the finite sets of selected pieces and copies have corresponding slots.

For each selected copy and piece, its generator-node list consists of the
matching tagged-node positions in the original descriptions. Restricting the
original joint type again gives equal types for these tagged lists. Source
compatibility identifies the tagged nodes with the literal shifts of their
images under `nodeEquiv`. Such shifts fix the root, commute with total
restrictions, and preserve and reflect all tree predicates on a summand.
Hence the two unshifted node lists have the same quantifier-free type, even
when the two insertion indices differ. Lemma 3.14 transfers every Boolean
equation on their tree generators. The source algebra equivalences and
`generator_eq` transfer these equations to the actual factor generators;
order isomorphisms of Boolean algebras preserve all finite Boolean operations.
Apply this to the finite meet with the selected signs. It includes repeated
nodes, opposite signs, and empty meets, so every corresponding copy entry
vanishes on exactly the same sign lists. The two evaluations select the same
sign lists because the expanded syntax is identical. Both disjunctions in
each rectangle criterion therefore agree. Lemma 7.13 gives equivalence of the
two original zero tests. Coercion of each dense subalgebra into its carrier
preserves the Boolean operations and reflects bottom, giving the stated
equivalence in the dense algebras themselves.
-/
theorem zero_iff_at_paired_source_successors
    {F : TestFamily.{u}} {C : InsertionChain F}
    {hlam : F.lam = Cardinals.lam.{u}}
    {H₀ H : Set (Ordinal.{u})}
    {hH₀ : H₀ ⊆ Set.Iio (Cardinals.lam.{u}).ord}
    {hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord}
    {A : CodeAlphabet.{x}}
    {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A (stationaryTaggedSum H₀ hH₀).Node}
    {includeNode : (stationaryTaggedSum H₀ hH₀).Node → (stationaryTaggedSum H hH).Node}
    {P : StageCodeParameters.{u, u + 1, y} C (stationaryTaggedSum H hH).Node}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (source : StageCodeSourceCompatibility C hlam ζ δ H₀ H hH₀ hH includeNode P)
    (α κ : F.Index) (hζα : ζ ≤ (α : InsertionChainIndex F))
    (hαδ : InsertionChainIndex.succ F α ≤ δ)
    (hζκ : ζ ≤ (κ : InsertionChainIndex F))
    (hκδ : InsertionChainIndex.succ F κ ≤ δ)
    (hold : ∀ (m : ℕ) (z : Fin m → (C.stage (α : InsertionChainIndex F)).dense)
      (w : Fin m → (C.stage (κ : InsertionChainIndex F)).dense),
      CodeTupleSimilarFin
        (fun i ↦ Code.finite (assignment.code (α : InsertionChainIndex F)
          hζα ((Order.le_succ _).trans hαδ) (z i)))
        (fun i ↦ Code.finite (assignment.code (κ : InsertionChainIndex F)
          hζκ ((Order.le_succ _).trans hκδ) (w i))) →
      ∀ t : FiniteBooleanTerm m, t.eval z = ⊥ ↔ t.eval w = ⊥)
    {n : ℕ}
    (a : Fin n → (C.stage (InsertionChainIndex.succ F α)).dense)
    (b : Fin n → (C.stage (InsertionChainIndex.succ F κ)).dense)
    (hsim : CodeTupleSimilarFin
      (fun i ↦ Code.finite (assignment.code (InsertionChainIndex.succ F α)
        (hζα.trans (Order.le_succ _)) hαδ (a i)))
      (fun i ↦ Code.finite (assignment.code (InsertionChainIndex.succ F κ)
        (hζκ.trans (Order.le_succ _)) hκδ (b i))))
    (hnew : ∃ i, ¬ ∃ z : (C.stage (α : InsertionChainIndex F)).dense,
      C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a i)
    (hmatch : ∀ i, (∃ z : (C.stage (α : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (α : InsertionChainIndex F)) z = a i) ↔
      ∃ z : (C.stage (κ : InsertionChainIndex F)).dense,
        C.codeDenseMap (Order.le_succ (κ : InsertionChainIndex F)) z = b i)
    (t : FiniteBooleanTerm n) : t.eval a = ⊥ ↔ t.eval b = ⊥ := by
  obtain ⟨i, hi⟩ := hnew
  have hu := P.element_ne_bot_of_new (a i) hi
  have hv := P.element_ne_bot_of_new (b i) (fun hb ↦ hi ((hmatch i).mpr hb))
  obtain ⟨expansion⟩ := assignment.exists_paired_successor_expansion
    α κ hζα hαδ hζκ hκδ a b hsim hmatch t
  have hz := StageCodeDescription.value_zero_iff_of_matching_tests α κ hu hv
    expansion.term expansion.old expansion.old' expansion.label expansion.label'
    expansion.copy expansion.node expansion.node' expansion.label_eq
    (fun f ↦ hold _ _ _ expansion.old_similar f)
    (source.signedProduct_zero_iff α κ hζα hαδ hζκ hκδ hu hv
      expansion.node expansion.node' expansion.node_types)
  rw [expansion.value_eq, expansion.value_eq'] at hz
  constructor
  · intro ha
    exact Subtype.ext (hz.mp (congrArg Subtype.val ha))
  · intro hb
    exact Subtype.ext (hz.mpr (congrArg Subtype.val hb))

end Paper.StageCodeAssignment
