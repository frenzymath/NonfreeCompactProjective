import Paper.Tree.RestrictionTestData
import Paper.Tree.RestrictionShape
import Paper.Tree.OmittedCutClosure
import Paper.Tree.FirstExitRecordPacking

/-!
# First-exit records for mixed primitive tests

Source: the record construction and mixed atomic checks of Lemma 4.14, pp. 29–30,
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The source first-exit list and three case labels determine all mixed primitive
tests on one normalized node value and one cut node. The list has at most `3k+4` entries.
Source: Lemma 4.14, pp. 29–30, “The record at the first exit” and “What the tests can see”.

Proof: write `K` for the cut. Its root membership and restriction closure are given by
`omittedTreeCut_root_mem` and `omittedTreeCut_restrict_mem`. Fix an outside node `w`
and its supplied least exit `k`. Every position before `k` is a triple: a scalar or
missing position would make that earlier restriction equal the outside node itself.
All three restrictions at every earlier level belong to `K` by the hypothesis.
Write `r_m = Res_k^m(w)`. If position `k` is a triple, no cut node extends the first
`k+1` triples of `w`: such an extension has the same tag and contains every scalar
in the support of each `r_m`, at least one of which is outside. Every later genuine
restriction has this excluded prefix and is outside. If position `k` is scalar or
missing, `w` is terminal. The earlier-triple observation forces its final scalar
position to equal `k`, and every `r_m` is `w` itself.

Choose a cut node `q` of length `k+1` with the first `k` triples of `w`. For `k>0`,
the earlier restrictions contain the tag and every unshifted scalar in those triples,
all below `beta`. Append the unshifted scalar zero in the same summand; all finite
nodes belong to that summand and `0<beta` follows from `theta<=beta`. For `k=0`,
choose a tag in `{0,1}` different from `gamma` and its scalar-zero length-one node.
Its support lies below `theta<=beta`, and its raw prefix at zero is empty.

List the earlier restrictions in order of level and then choice, retaining repetitions,
and append `q`. For each choice `m`, assign case label zero when `r_m` is in `K`,
and append `r_m`. Assign label one when `r_m` is outside but has a strictly larger
cut sibling, and append the least such sibling `d_m`. Assign label two otherwise,
and append nothing. The minimum exists because the sibling fibre at length `k+1`
and the specified prefix is ordered by its final ordinal, a well-order; this applies
also at `k=0`, where different blocks share the empty prefix. There are `3k` earlier
restrictions, one `q`, and at most three additional nodes. Choose this record once
for each outside node, using classical choice.

We describe all four primitive tests on `s`, a normalized value of `w`, and `y` in
`K`. A value `s` inside `K` is one of the named earlier restrictions or a case-zero
value `r_m`; its equality to `y` is equality to that name. Every other value is
outside and cannot equal `y`. Every value `s` is nonroot. Initial-segment comparison
`s` below `y` is equality, since a terminal's final scalar cannot be a triple in a
longer node; the reverse comparison is equality or the condition that `y` is root.

For prefix equality at zero both truncated lists are empty. At a positive level `i`,
if `length(s)<=i`, the finite value ends in a scalar, and prefix equality reduces to
equality: shorter nodes have a different prefix length, while a longer node has a
triple at that scalar position. If `length(s)>i`, its prefix is that of `w`. For
`i<k` compare `y` to the named `Res_i^0(w)` at prefix level `i`. For `i=k` use `q`.
For `i>k` a shorter cut node has the wrong length, a cut node of length `i` ends
in a scalar, and a longer matching node would extend the excluded prefix. Thus no
cut node has that prefix. Prefix equality is symmetric, giving both orientations.

An infinite value has no sibling comparison in either direction. If `s` has finite
length `i+1`, a sibling must have that length and the same prefix at `i`. For `i<k`,
`s` is a named earlier restriction. For `i>k`, no cut node has the excluded prefix.
For `i=k`, membership of the fibre is tested by length `k+1` and prefix equality with
`q`, and `s` is an `r_m`. In case zero use the named `r_m`. In case one, within
the fibre `y<r_m` iff `y<d_m`, and `r_m<y` iff `y=d_m` or `d_m<y`, because no
cut sibling lies between `r_m` and the least larger cut sibling `d_m`. In case two
all cut siblings are strictly below `r_m`. Outside the fibre both comparisons fail.
These rules also cover the scalar-at-`k` case, where all three `r_m` coincide.

The common length tells which normalized values fix the starting node and all their
resulting lengths. The common `k` and the case labels identify every slot of the list.
When the lists agree, all the named nodes in the foregoing tests agree. Every decision
for equality, both initial-segment orientations, prefix equality and both sibling-order
orientations is therefore the same for the two outside nodes, as asserted. -/
theorem omittedTree_first_exit_mixed_record (γ : (Cardinals.lam.{u}).ord.ToType)
    (β : Ordinal.{u}) (hθ : (Cardinals.theta.{u}).ord ≤ β)
    (hβ : β ≤ (Cardinals.lam.{u}).ord)
    (k : {w : (omittedStationaryTree γ).Node // w ∉ omittedTreeCut γ β} → ℕ)
    (hk : ∀ w, (∃ m : Fin 3, w.val.restrict (k w) m ∉ omittedTreeCut γ β) ∧
      ∀ i < k w, ∀ m : Fin 3, w.val.restrict i m ∈ omittedTreeCut γ β) :
    ∃ cases : {w : (omittedStationaryTree γ).Node // w ∉ omittedTreeCut γ β} →
        Fin 3 × Fin 3 × Fin 3,
      ∃ params : {w : (omittedStationaryTree γ).Node // w ∉ omittedTreeCut γ β} →
          List (omittedTreeCut γ β),
        (∀ w, (params w).length ≤ 3 * k w + 4) ∧
        ∀ w w', w.val.length = w'.val.length → k w = k w' →
          cases w = cases w' → params w = params w' →
          ∀ s : Tree.RestrictionIndex, ∀ y ∈ omittedTreeCut γ β,
            ∀ test : Tree.PrimitiveTest,
              (test.Holds (w.val.restrictionValue s) y ↔
                test.Holds (w'.val.restrictionValue s) y) ∧
              (test.Holds y (w.val.restrictionValue s) ↔
                test.Holds y (w'.val.restrictionValue s)) := by
  obtain ⟨cases, params, hbound, htests⟩ := Tree.firstExit_mixed_record
    (omittedTreeCut γ β) (omittedTreeCut_root_mem γ β)
    (omittedTreeCut_restrict_mem γ β) k hk
  refine ⟨cases, params, ?_, htests⟩
  intro w
  exact (hbound w).trans (by omega)

end Paper
