import Paper.Codes.SourceStage
import Paper.BooleanAlgebra.CodeRepresentation
import Paper.BooleanAlgebra.InsertionZeroTest
import Paper.Tree.TypeRestriction
import Paper.Tree.CellTest
import Paper.Codes.StageBaseOrdinary
import Paper.Codes.SourceStageComparison

/-!
# Ordinary representations by the source's stage codes

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.14,
§7.4, printed pp. 49–52.

This is the corrected target binding. The source compatibility records the tree
factors and literal tagged maps fixed throughout §7.4. The older generic statement
`Paper.stage_codes_ordinary` omitted this context and is not used here.
-/

namespace Paper

universe u x y

/-- Stage codes of Definition 7.11 ordinarily represent the final dense stage,
including every initial segment and restart.

Source: Proposition 7.14, §7.4, printed pp. 51–52, with the tree-factor and
literal-tagged-sum context on pp. 49–50.

Proof: An equation `p = q` is equivalent to vanishing of its symmetric difference,
so compare zero tests on two tuples with similar codes. Every coded element can
be traced back along the compatible dense embeddings to the initial stage or a
genuinely new successor element: take its least stage of appearance in the interval;
a noninitial limit is excluded by `limit_union`. Retention and the successor code
and value equations identify its code and value with that origin. Injectivity of
the embeddings preserves and reflects the resulting Boolean equations.

Induct on the finite number of distinct marker stages outside Base subcodes in
the two tuples. Finiteness follows from the finite code syntax. The equal shapes
locate corresponding marker slots. By `source.marker_eq`, these are the literal
length-one nodes `(lambda * alpha)`. Their equality and sibling-order tests recover
the same ordered pattern of distinct stages on both sides, so the two numbers
are equal. If there are no such markers, the origin description and disjoint
alphabet constructors show that every input is a retained Base code. Unwrap Base;
`source.include_types` reflects similarity of the initial finite-code tuples, and
`hinitial` transfers every equation on them. The compatible embeddings transfer
these equations to the compared stages.

Otherwise select the largest marker on each side. An old input or selected piece
at that insertion has a strictly earlier origin, so its outside markers precede
the enclosing marker. Hence each occurrence of a largest marker is at the outside
of an input code. Substitute its recorded finite term, keeping all remaining
inputs as old inputs. Equal shapes give exactly the same syntax, ordered piece
labels, copy labels, and old/new slots on both sides. Move these computations to
the corresponding successor stages, using the origin equations and the injective
compatible embeddings. A zero insertion has no genuinely new dense elements,
by `oldDense_eq`, the zero branch of `booleanInsertion`, and the successor map
identification, so each selected outside insertion is positive.

Adjoin every used piece to the old inputs and apply the one-insertion criterion
`insertion_zero_iff`. The retained old-input and piece codes are corresponding
selections from the original joint parameter lists. `Tree.qftp_restrictions`
therefore gives similarity for these codes, including all repetitions. The last
marker is absent, so induction gives the same off-piece zero test and the same
zero test for each old signed rectangle entry.

For a selected piece and copy, the signed generator-node lists are corresponding
selections from the original joint type. `source.taggedNode_eq` identifies them
with literal shifts in their respective stationary summands. Definition 4.11's
shift preserves and reflects the tree predicates and commutes with restrictions;
thus the unshifted lists have the same quantifier-free type. The node and algebra
equivalences in `source`, together with `source.generator_eq`, identify their
values with the named tree generators in the actual factors. Apply
`Tree.equation_iff_of_qftp_eq` (equivalently the repeated-entry form of the cell
test) to transfer the vanishing of every signed copy entry. Consequently the
same old or copy entry vanishes in each corresponding rectangle. The expanded
syntax chooses the same sign lists, and `insertion_zero_iff` transfers the original
zero test. This completes the induction. Limit retention and the arbitrary bounds
`ζ ≤ δ` include the final limit, initial segments, zero insertions, and restarts;
when `ζ = δ`, only the Base case is needed.
-/
theorem stage_codes_ordinary_of_sourceCompatible
    {F : TestFamily.{u}} (C : InsertionChain F)
    (hlam : F.lam = Cardinals.lam.{u})
    (H₀ H : Set (Ordinal.{u}))
    (hH₀ : H₀ ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (A : CodeAlphabet.{x})
    (ζ δ : InsertionChainIndex F) (hζδ : ζ ≤ δ)
    (initialCode : (C.stage ζ).dense → FiniteCode A (stationaryTaggedSum H₀ hH₀).Node)
    (includeNode : (stationaryTaggedSum H₀ hH₀).Node → (stationaryTaggedSum H hH).Node)
    (P : StageCodeParameters.{u, u + 1, y} C (stationaryTaggedSum H hH).Node)
    (source : StageCodeSourceCompatibility C hlam ζ δ H₀ H hH₀ hH includeNode P)
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a))) :
    CodeRepresentation.IsOrdinary
      (fun a : (C.stage δ).dense ↦
        Code.finite (assignment.code δ hζδ le_rfl a)) := by
  classical
  by_cases hzero : ∀ (α : F.Index), ζ ≤ (α : InsertionChainIndex F) →
      InsertionChainIndex.succ F α ≤ δ → (C.successor α).parameters.element = ⊥
  · exact assignment.isOrdinary_of_zero_insertions hinitial source.include_root
      (fun a b h ↦ (source.include_types a b).mpr h) hzero
  · refine (CodeRepresentation.isOrdinary_iff_zero_tests
      (fun a : (C.stage δ).dense ↦
        Code.finite (assignment.code δ hζδ le_rfl a))).mpr ?_
    intro n a b hsim t
    by_cases hbase : ∀ i, ∃ a₀ : (C.stage ζ).dense,
        C.codeDenseMap hζδ a₀ = a i
    · exact assignment.zero_iff_of_base_preimages hinitial source.include_root
        (fun a b h ↦ (source.include_types a b).mpr h)
        δ δ hζδ le_rfl hζδ le_rfl a b hsim hbase t
    · exact assignment.zero_iff_of_nonbase_sourceCompatible source hinitial
        δ δ hζδ le_rfl hζδ le_rfl a b hsim hbase t

end Paper
