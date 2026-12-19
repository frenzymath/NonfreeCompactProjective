# Review of Proposition 10.17 (target `paper-10.17`)

## Source statement

The source is `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 10.17, page 74 (section 10.6):

> Proposition 10.17 (The retraction of spaces). There exist nonempty extremally disconnected
> compact Hausdorff spaces and a retraction satisfying both conditions of Definition 10.13.

Definition 10.13 is on page 70. It says that for nonempty extremally disconnected compact Hausdorff spaces `S` and `T`, a continuous map `r : S → T` is a retraction when it has a continuous section `i : T → S` with `r i = id_T`, and requires:

1. `S \ T` is dense in `S`, identifying `T` with the closed image of `i`; and
2. for every nonempty clopen `C ⊆ S` disjoint from `T` and every nonempty clopen `V ⊆ T`, there is no continuous surjection `C → V`.

## Lean statement

The target module `Targets.RetractionOfSpaces` declares:

```lean
theorem exists_retractClopenObstruction :
    ∃ (S T : Stonean.{u}) (i : C(T, S)) (r : C(S, T)),
      RetractClopenObstruction i r := by
  sorry
```

Here `C(X, Y)` is Mathlib's bundled `ContinuousMap X Y`. The target is universe-polymorphic; both witnesses are placed in the same universe `u`, which is a type-theoretic presentation choice and does not add a mathematical size hypothesis. The spaces supplied by the paper can be represented in one common universe (and the construction uses the same-universe Boolean-algebra data), so this does not change the existence claim.

## Hypothesis and conclusion matching

- The paper's two nonempty extremally disconnected compact Hausdorff spaces are the witnesses `S T : Stonean.{u}` together with the fields `source_nonempty : Nonempty S` and `target_nonempty : Nonempty T` of `RetractClopenObstruction i r`.
- A Mathlib `Stonean` is `CompHausLike (fun X => ExtremallyDisconnected X)`. Its underlying `TopCat` has `CompactSpace` and `T2Space` instances and the `ExtremallyDisconnected` property. Thus it is exactly an extremally disconnected compact Hausdorff space; no stronger separation, finiteness, cardinal, or site condition is introduced.
- The paper's continuous section `i : T → S` and retraction `r : S → T` are the existentially quantified bundled maps `i : C(T,S)` and `r : C(S,T)`.
- The equation `r i = id_T` is the field `retract : Function.LeftInverse r i`, whose pointwise meaning is `∀ t, r (i t) = t`. This also supplies the paper's injectivity/closed-image identification of `T` with `Set.range i`; those are consequences, not additional hypotheses.
- Definition 10.13(i), `S \ i(T)` dense in `S`, is `dense_compl : Dense (Set.range i)ᶜ`. `Set.range i` is exactly the image identified with `T`, and `ᶜ` is complement in `S`.
- For Definition 10.13(ii), `C : Set S` and `V : Set T` are automatically subsets of the indicated ambient spaces. `IsClopen C` and `IsClopen V` express that they are clopen in those ambient topologies; `C.Nonempty` and `V.Nonempty` express the two nonemptiness hypotheses; and `Disjoint C (Set.range i)` is exactly `C ∩ i(T) = ∅`.
- The final field quantifies over every `f : C(C,V)`, i.e. every continuous map between the subtype spaces carrying the inherited subspace topologies, and asserts `¬ Function.Surjective f`. This is exactly the paper's prohibition of any continuous surjection `C → V`, with no restriction that `f` be induced by `r`.

## Definition and primitive matching

`Paper.RetractClopenObstruction` is a Prop-valued structure whose fields are precisely the data above. Its use of `Set.range`, complement, `Dense`, `IsClopen`, `Disjoint`, `Set.Nonempty`, `Function.LeftInverse`, and `Function.Surjective` is the standard Mathlib meaning of the corresponding set/topological/function notions. `C(C,V)` is the standard continuous-map type on subtypes, so its topology is the subspace topology intended by “clopen subspace” in the paper. The structure permits independent universes for `S` and `T`, while this target chooses a common universe; this is harmless universe bookkeeping and no semantic condition from the paper is lost or added.

The Boolean-algebra witnesses, Stone duality construction, and proof dependencies in the theorem docstring justify the existence but are not part of the target's proposition. No Boolean algebra, cardinal bound, sheaf, or other proof-side object is incorrectly exposed as a hypothesis or conclusion.

Verdict: locked
