import Paper.BooleanAlgebra.RelativeIntervalRecursion
import Paper.BooleanAlgebra.InsertionChainComplement

/-! # Restarting an insertion chain on a complementary interval

Source: Proposition 7.21, the construction of the algebras `D_alpha` on
printed pp. 56–57 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Any chosen dense algebra of the old complementary interval starts a chain
whose final completion is that complementary interval in the original final stage.

Source: Proposition 7.21, pp. 56–57, using Lemma 7.19 and Proposition 7.3.

Proof: put `c = not u_gamma` in the original gamma stage, and let `c_alpha`
be its image at each later stage. At gamma the intersection with the insertion
point is zero. Lemma 7.19 therefore identifies the interval at gamma+1 with the
old interval by its specified old map. Start with the given dense algebra `D`.
Use that old interval itself as the carrier of the reconstructed gamma+1 stage;
remember the just obtained isomorphism with the actual gamma+1 interval.

Proceed recursively. At alpha >= gamma+1, the insertion point in the relative
interval is `c_alpha meet u_alpha`. If it is zero use the idle insertion. Otherwise
choose a maximal disjoint family of positive elements of the current dense
algebra below this point. Existence follows by maximality, density makes the
join equal to the point, and ccc makes the family countable, so it can be
labelled by a subset of the natural numbers. Apply Definition 7.1 with the
specified generating set `F.GGenerators alpha`. Proposition 7.3 gives density,
ccc, and the injective old map. Lemma 7.19 identifies this completion and old
map with the next original relative interval. Thus these identifications
commute with every earlier embedding; define direct embeddings by transport
of the original interval embeddings, and successor carriers literally by the
chosen insertion outputs, as required by `InsertionChainStep.stage_eq`.

At a limit greater than gamma+1, take the union of earlier dense images inside
the actual relative interval, transporting the earlier maps by the recorded
isomorphisms. Every finite set is contained in a common earlier stage, so the
union is a Boolean subalgebra. To prove density, for positive x below c_delta
choose positive a in the ORIGINAL dense algebra A_delta below x. Its original
limit-union clause puts a in an earlier stage beta. Increase beta to at least
gamma+1. Both a and c are then in that old stage; injectivity reflects a <= c.
The reconstructed dense algebra at beta supplies a positive element below a,
and hence below x. Take the actual relative interval as the limit carrier.
This proves both stage density and precisely the required limit-union clause.
The same argument covers the final limit, and composition follows from the
original embeddings and the commuting interval identifications.

To give a full chain, all stages strictly below gamma+1 are the fixed initial
relative interval with dense algebra D, identity maps, and zero insertions.
For these insertions choose the empty family of pieces and still use the
specified generating set. Their output stages and maps are literally unchanged.
This padding is compatible with every later map, satisfies all limit clauses,
and makes the initial stage ccc and dense. The constructed chain is source
compatible because each successor uses exactly its designated old dense
algebra and exactly the specified generators. Its gamma+1 stage is the stated
seed, and its final carrier is isomorphic to the actual final relative interval.
Boolean embeddings preserve complements, so the final bound is the complement
of the transported omitted insertion point. A zero complement gives the trivial
relative algebra and the same construction has only idle relative insertions. -/
theorem exists_complementary_interval_restart
    {F : TestFamily.{u}} (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (γ : F.Index)
    (D : BooleanSubalgebra (BooleanInterval (C.successor γ).parameters.elementᶜ))
    (hD : IsDenseSubalgebra D) :
    ∃ (R : InsertionChain F)
      (e : (R.stage ⊤).Carrier ≃o
        BooleanInterval (C.embedding (α := (γ : InsertionChainIndex F))
          (β := ⊤) le_top (C.successor γ).parameters.element)ᶜ),
      R.IsSourceCompatible ∧
        R.stage (InsertionChainIndex.succ F γ) =
          { Carrier := BooleanInterval (C.successor γ).parameters.elementᶜ
            dense := D } := by
  let S : InsertionStage :=
    { Carrier := BooleanInterval (C.successor γ).parameters.elementᶜ
      dense := D }
  obtain ⟨seedIso, _⟩ := (C.successor γ).complementary_interval_iso
  obtain ⟨R, e, hR, hseed⟩ := exists_relative_interval_restart C hC
    (γ : InsertionChainIndex F) (InsertionChainIndex.succ F γ) (Order.le_succ _)
    (C.successor γ).parameters.elementᶜ S seedIso hD
  have hbound : C.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
      (C.successor γ).parameters.elementᶜ =
      (C.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
        (C.successor γ).parameters.element)ᶜ := map_compl' _ _
  let finalIso := Set.orderIsoOfEq _ _ (congrArg Set.Iic hbound)
  exact ⟨R, e.trans finalIso, hR, hseed⟩

end Paper
