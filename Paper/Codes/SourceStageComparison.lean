import Paper.Codes.SourceJointOrigin
import Paper.Codes.SourceSuccessorComparison

/-!
# The positive-marker induction for source stage codes

Source: Proposition 7.14, printed p. 52, with Definition 7.11, pp. 49–50,
of `literature/nonfree_tree_algebra_lecture.pdf`.

The Base-tuple case and literal marker comparisons are proved separately.
This module isolates the remaining induction, with possibly different current
stages on the two sides so that recursive comparisons of old inputs fit it.
-/

namespace Paper.StageCodeAssignment

universe u x y

set_option backward.isDefEq.respectTransparency false in
/-- Similar stage-code tuples with a nonbase origin have identical zero tests.
The tuples may lie at different stages of the same restart interval.

Source: the positive-marker induction in Proposition 7.14, printed p. 52,
using Definition 7.11, pp. 49–50, Lemma 7.13, p. 51, and Lemma 3.14, pp. 16–17.

Proof: give each finite code the finite collection of marker positions outside
Base subcodes. The shape fixes this collection. The first insertion address
reads its marker, and restricting the joint parameter type to all these
positions gives equal marker types. Every recorded insertion arises at a new
successor origin by the origin dichotomy; zero insertions have no new dense
elements. Source compatibility therefore identifies these markers with their
literal length-one nodes. Equality and sibling order of literal markers recover
the equality and order of their tags. Thus the two finite marker collections
have the same number of distinct stages and matching maximal stages. Induct
simultaneously for all current stages and tuples on this common number.

If the number is zero, origin classification and the disjoint Base/insertion
symbols imply that all inputs have base origins. Reflect similarity through
Base and the source inclusion, apply the initial ordinary representation, and
transport the zero tests by the injective dense-stage maps. This is precisely
zero_iff_of_base_preimages and contradicts no additional hypotheses; the
nonbase premise merely excludes this case for the initial invocation.

For a positive number select corresponding maximal marker stages. Old-input
and piece subcodes at an insertion have origins strictly before that insertion,
as follows by interval origin classification. Hence maximal markers occur
only at the outside of input codes. Keep every other input as an old input,
expand maximal-stage inputs by their chosen description_value equations, and
move both evaluations to their respective maximal successor stages. Retention,
compatible embedding composition and injectivity preserve and reflect zero.
Equal shapes give the same finite substituted term, piece labels, copy labels
and ordered old/new input positions on the two sides.

Adjoin all used piece elements to the old-input lists. Their codes are matching
selections of subcodes in the original lists; selecting the corresponding
joint addresses, with repetitions, proves similarity. No maximal marker remains
in these old lists, so their number of distinct stages is smaller. For every
old zero test needed below, use zero_iff_of_base_preimages if that comparison
has base origins; otherwise apply the induction hypothesis at these two old
stages. This transfers both the off-piece test and every old signed rectangle
entry in insertion_zero_iff.

In each selected copy the generator-node lists are matching selections of
original joint addresses. The literal taggedNode_eq maps preserve and reflect
the tree predicates and commute with restrictions, so their unshifted types
agree. Source node and algebra equivalences identify the generator values
exactly, by generator_eq. The signed tree-cell transfer, including repeated
nodes and opposite signs, gives equal zero status for every corresponding
factor entry. Equal syntax selects equal sign lists and rectangles. The old
and factor tests therefore agree, and insertion_zero_iff transfers the original
zero test. This proves the induction. Interval origin classification and code
retention already cover limits, zero insertions and arbitrary restarts.
-/
theorem zero_iff_of_nonbase_sourceCompatible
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
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a)))
    (β γ : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (hζγ : ζ ≤ γ) (hγδ : γ ≤ δ)
    {n : ℕ} (a : Fin n → (C.stage β).dense) (b : Fin n → (C.stage γ).dense)
    (hsim : CodeTupleSimilarFin
      (fun i ↦ Code.finite (assignment.code β hζβ hβδ (a i)))
      (fun i ↦ Code.finite (assignment.code γ hζγ hγδ (b i))))
    (hnonbase : ¬ ∀ i, ∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζβ a₀ = a i)
    (t : FiniteBooleanTerm n) : t.eval a = ⊥ ↔ t.eval b = ⊥ := by
  classical
  -- Outside origins suffice: each recursive old tuple is at a smaller first stage.
  revert γ hζβ hβδ hζγ hγδ n a b hsim hnonbase t
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro γ hζβ hβδ hζγ hγδ n a b hsim hnonbase t
    obtain ⟨α, κ, hζα, hαβ, hζκ, hκγ, a', b', hma, hmb, hnew, _hnewb, hmatch⟩ :=
      assignment.exists_common_last_origin source β γ hζβ hβδ hζγ hγδ a b hsim hnonbase
    have hαδ := hαβ.trans hβδ
    have hκδ := hκγ.trans hγδ
    have hlt : (α : InsertionChainIndex F) < β :=
      (Order.lt_succ_of_not_isMax (not_isMax_of_lt (WithTop.coe_lt_top α))).trans_le hαβ
    have hcodesA (i : Fin n) :
        assignment.code (InsertionChainIndex.succ F α)
          (hζα.trans (Order.le_succ _)) hαδ (a' i) =
        assignment.code β hζβ hβδ (a i) := by
      rw [← hma i, assignment.retain]
    have hcodesB (i : Fin n) :
        assignment.code (InsertionChainIndex.succ F κ)
          (hζκ.trans (Order.le_succ _)) hκδ (b' i) =
        assignment.code γ hζγ hγδ (b i) := by
      rw [← hmb i, assignment.retain]
    have hsim' : CodeTupleSimilarFin
        (fun i ↦ Code.finite (assignment.code (InsertionChainIndex.succ F α)
          (hζα.trans (Order.le_succ _)) hαδ (a' i)))
        (fun i ↦ Code.finite (assignment.code (InsertionChainIndex.succ F κ)
          (hζκ.trans (Order.le_succ _)) hκδ (b' i))) := by
      simpa only [hcodesA, hcodesB] using hsim
    have hold (m : ℕ) (z : Fin m → (C.stage (α : InsertionChainIndex F)).dense)
        (w : Fin m → (C.stage (κ : InsertionChainIndex F)).dense)
        (hs : CodeTupleSimilarFin
          (fun i ↦ Code.finite (assignment.code (α : InsertionChainIndex F)
            hζα ((Order.le_succ _).trans hαδ) (z i)))
          (fun i ↦ Code.finite (assignment.code (κ : InsertionChainIndex F)
            hζκ ((Order.le_succ _).trans hκδ) (w i))))
        (s : FiniteBooleanTerm m) : s.eval z = ⊥ ↔ s.eval w = ⊥ := by
      by_cases hbase : ∀ i, ∃ z₀ : (C.stage ζ).dense, C.codeDenseMap hζα z₀ = z i
      · exact assignment.zero_iff_of_base_preimages hinitial source.include_root
          (fun a b h ↦ (source.include_types a b).mpr h)
          (α : InsertionChainIndex F) (κ : InsertionChainIndex F)
          hζα ((Order.le_succ _).trans hαδ) hζκ ((Order.le_succ _).trans hκδ)
          z w hs hbase s
      · exact ih (α : InsertionChainIndex F) hlt (κ : InsertionChainIndex F)
          hζα ((Order.le_succ _).trans hαδ) hζκ ((Order.le_succ _).trans hκδ)
          z w hs hbase s
    have hz := assignment.zero_iff_at_paired_source_successors source
      α κ hζα hαδ hζκ hκδ hold a' b' hsim' hnew hmatch t
    have hza : t.eval a = ⊥ ↔ t.eval a' = ⊥ := by
      simpa only [hma] using C.codeDenseMap_eval_eq_bot_iff hαβ a' t
    have hzb : t.eval b = ⊥ ↔ t.eval b' = ⊥ := by
      simpa only [hmb] using C.codeDenseMap_eval_eq_bot_iff hκγ b' t
    exact hza.trans (hz.trans hzb.symm)

end Paper.StageCodeAssignment
