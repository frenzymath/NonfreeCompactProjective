import Paper.BooleanAlgebra.RebasedIntervalInsertionStep
import Paper.BooleanAlgebra.ConstantInsertionChain
import Paper.BooleanAlgebra.IntervalChainLimitDensity
import Paper.BooleanAlgebra.InsertionProperties
import Paper.BooleanAlgebra.RelativeIntervalSequence

/-! # Recursively reconstructing a relative insertion chain

Source: the successor and limit construction in Proposition 7.21, printed
pp. 56--57 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A dense seed, identified with an old relative interval at a chosen stage,
can be continued to a source-compatible full chain with the same final interval.

Source: Proposition 7.21, pp. 56--57; this states its continuation construction
separately from the complementary-interval seed supplied by Proposition 7.3.

Proof: for each index `alpha` let its comparison carrier be the original
interval below the image of `c` at `max zeta alpha`. Before and at `zeta`, use
`S`, with the given comparison isomorphism, as the reconstructed stage. Maps
between these stages are identities. Choose zero insertion parameters with
old dense algebra `S.dense` and generators `F.GGenerators alpha`. The original
source-compatible successor parameters supply nontriviality, Knaster, and
generation of these factors. Empty piece families satisfy maximality at zero.
Thus both the carrier and dense algebra at `zeta` are literally `S`.

Beyond `zeta`, recurse on the successor/limit decomposition of the index,
retaining at every stage a complete ccc stage, density, and an isomorphism to
its comparison carrier. At a successor `alpha+1`, transfer the old dense
algebra to the actual original interval by that isomorphism. Apply
`exists_interval_insertion_step` to the original successor parameters there.
It gives parameters at the restricted point `c_alpha meet u_alpha` and an
isomorphism of their insertion output to the next actual original interval,
commuting with the actual old interval map. Choose parameters directly in the
reconstructed old carrier with its own dense algebra, the specified generators,
and the inverse image of that point, using `exists_insertionParameters`.
The generation certificate is the original successor certificate rewritten
using source compatibility. Apply `booleanInsertion_congr` to the old-stage
comparison isomorphism and these two choices. Composing its output isomorphism
with the preceding interval-output isomorphism gives the next comparison map.
Take the reconstructed successor stage LITERALLY to be the output of these
parameters. This supplies `stage_eq` as an equality, rather than treating an
isomorphism of carriers as an equality. Proposition 7.3 gives density, ccc,
injectivity, and inclusion of the reconstructed old dense algebra.

At a limit beyond the seed, use the actual original interval as the carrier.
Take the Boolean-subalgebra closure of all transported earlier reconstructed
dense images with indices at least `zeta`. This defines the stage even before
proving that the union is increasing. Each earlier dense algebra transfers to
a dense algebra of its actual original interval. The theorem
`InsertionChain.interval_union_orderDense`, applied to these transferred
algebras, proves density of their images at the limit and hence of their
closure. The old interval inherits ccc from its original stage. Use the
identity as the comparison isomorphism at this limit. This also applies when
the limit is the final stage.

Once the recursion is defined, define every direct map by conjugating the
original relative-interval embedding with the two comparison isomorphisms;
use the clipped index `max zeta alpha` also for stages before the seed.
Original identity, composition, and injectivity prove those fields for the
new maps. The commuting old-map equations at a successor give `old_eq` for
the literal output chosen above. Induction on the target stage proves dense
inclusion: before the seed it is the identity, at a successor compose the
previous dense inclusion with the insertion's old dense inclusion, and at a
limit the image is a member of the generating union.

At a nonzero limit beyond the seed, this dense inclusion makes the generating
union a Boolean subalgebra: move any two representatives to the maximum of
their two proper indices, which is still proper; complement, top and bottom
are preserved by the relative maps. Consequently its closure is the union
itself. More explicitly, closure induction handles a generator by its index,
complement at the same index, and binary operations at the maximum index.
This gives exactly `limit_union`. At a nonzero limit at or before the seed,
choose any proper predecessor (the index is not minimal) and use the identical
seed representative. Set the initial stage to the seed, so `stage_zero` also
holds. Every successor uses exactly its preceding reconstructed dense algebra
and `F.GGenerators`, establishing source compatibility. Finally `max zeta top`
is `top`, so the last comparison isomorphism has precisely the stated final
interval as codomain. The construction allows `c=0`, `zeta=top`, and zero
restricted insertion points throughout. -/
theorem exists_relative_interval_restart
    {F : TestFamily.{u}} (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (η ζ : InsertionChainIndex F) (hηζ : η ≤ ζ) (c : (C.stage η).Carrier)
    (S : InsertionStage.{u})
    (seedIso : S.Carrier ≃o BooleanInterval (C.embedding hηζ c))
    (hS : IsDenseSubalgebra S.dense) :
    ∃ (R : InsertionChain F)
      (e : (R.stage ⊤).Carrier ≃o BooleanInterval (C.embedding (β := ⊤) le_top c)),
      R.IsSourceCompatible ∧ R.stage ζ = S := by
  classical
  let D := RelativeStageData.sequence C hC hηζ c S seedIso hS
  choose step hstepD hstepG using
    RelativeStageData.sequence_successor C hC hηζ c S seedIso hS
  let R : InsertionChain F :=
    { initial := S
      stage := fun α ↦ (D α).stage
      stage_zero := by
        dsimp only [D]
        rw [RelativeStageData.sequence_seed C hC hηζ c S seedIso hS _
          (InsertionChainIndex.zero_le F ζ)]
        rfl
      stage_ccc := fun α ↦ (D α).ccc
      stage_dense := fun α ↦ (D α).dense
      embedding := fun {α β} h ↦ (D α).map (D β) h
      embedding_injective := fun h ↦ RelativeStageData.map_injective _ _ h
      embedding_id := fun α ↦ (D α).map_id
      embedding_comp := fun {α β γ} hab hbc ↦ (D α).map_comp (D β) (D γ) hab hbc
      embedding_dense := fun h a ha ↦
        RelativeStageData.sequence_map_dense C hC hηζ c S seedIso hS h a ha
      successor := step
      limit_union := fun δ hδ a ha ↦
        RelativeStageData.sequence_limit_union C hC hηζ c S seedIso hS δ hδ a ha }
  let e : (R.stage ⊤).Carrier ≃o
      BooleanInterval (C.embedding (β := ⊤) le_top c) :=
    (D ⊤).iso.trans (C.intervalIndexIso c (hηζ.trans (le_max_left ζ ⊤)) le_top
      (max_eq_right (show ζ ≤ (⊤ : InsertionChainIndex F) from le_top)))
  refine ⟨R, e, ⟨hstepD, hstepG⟩, ?_⟩
  change (D ζ).stage = S
  dsimp only [D]
  rw [RelativeStageData.sequence_seed C hC hηζ c S seedIso hS ζ le_rfl]
  rfl

end Paper
