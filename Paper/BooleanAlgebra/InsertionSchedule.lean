import Paper.BooleanAlgebra.FirstAppearance
import Paper.Ordinal.PairReservation

/-!
# Scheduling every element of an insertion chain

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the paragraph before Definition 8.7,
Definition 8.7, and the paragraph following it, p. 60.

A reservation of turns is fixed before any chain is built. The existing rule `indexStageSubset`
indexes each first-appearance subset using only the stage just constructed and the earlier
stage embeddings. A final element's turn is the reserved turn of its unique first-appearance
pair. No surjectivity onto the turns is required, so empty index lists and unused turns are
permitted.
-/

universe u v

namespace Paper

/-- Every final element of an insertion chain has a distinct turn below the final stage, at
which it already exists, assigned by the reservation of its first stage and its local index.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 8.7 and the two surrounding
scheduling paragraphs, p. 60.

The quantifier order fixes `τ` before `K`. The already defined rule `indexStageSubset` has no
chain argument. At stage `β`, apply it to `K.newElements β` and the current stage-size bound;
these data use only the carrier at `β` and the earlier images. The bound is a proposition, so
the indexing does not depend on the proof chosen for it. Injectivity of `turn` expresses that
at most one final element has any given turn. The last clause records both presence at the
turn and recognition by any compatible family of maps, including ordinary Boolean maps.

Proof (postponed to stage 3): Apply `exists_pair_reservation` to `F.uncountable`, and transport
the resulting embedding along `Ordinal.ToType.mk` to obtain `τ` on `F.Index`. Its lower bound
is preserved by this order isomorphism. The fixed indexing rule is `indexStageSubset`: from
the size bound on a carrier, `Cardinal.mk_ord_toType` and `Cardinal.le_def` choose an embedding
of that carrier into `F.Index` and restrict it to the specified subset. The rule's only inputs
are that carrier, its subset, and its cardinal bound, so it is independent of any future chain.

Fix `K` and the initial dense-algebra bound. Lemma 8.6 bounds all complete stages and says
that every final element is an earlier-stage image. Restrict its cardinal bounds to the proper
stages to get `hsize`. The online-indexing lemma gives the embeddings of first-appearance
subsets whose displayed identity identifies them with `indexStageSubset`. Hence the local
index of each new element is available as soon as that stage has been constructed.

For a final element `x`, choose the least proper stage `β` whose embedding into the final
stage has `x` in its range. Such a stage exists by Lemma 8.6 and has a least member because
`F.Index` is well ordered. Injectivity of that embedding gives a unique preimage `y`. If `y`
were in an earlier stage image, composition compatibility would put `x` in an earlier final
image, contradicting minimality. Thus `y` belongs to `K.newElements β`. Conversely, any new
element at `β` has first final appearance exactly `β`: an earlier final representation would,
by compatibility and injectivity of the embedding from `β` to the final stage, give an earlier
representation within `β`. Define
`turn x = τ (β, indexStageSubset F.lam (K.newElements β) (hsize β) y)`.

If two turns agree, injectivity of `τ` identifies their first stages and local indices.
Injectivity of `indexStageSubset` then identifies their new elements and their final images.
Thus `turn` is an embedding, and the preceding first-appearance observation gives the
displayed assignment formula. All turns lie in `F.Index`, so are strictly below the final
stage. No surjectivity is asserted; unused reserved pairs contribute no assigned element.

Finally `β ≤ τ (β, ξ)` places a first-appearance element in its assigned stage using the
chain embedding. Composition compatibility makes its image there map to `x` at the final
stage. For any compatible maps `q`, their compatibility with that last embedding gives
`q (turn x) y = q ⊤ x`. In particular a zero image in the final map is already zero at the
turn. This argument requires no preservation of infinite joins by the maps `q`.
-/
theorem exists_insertionChain_schedule (F : TestFamily.{u}) :
    ∃ τ : (F.Index × F.Index) ↪ F.Index,
      (∀ β ξ : F.Index, β ≤ τ (β, ξ)) ∧
        ∀ (K : InsertionChain F) (_hA0 : Cardinal.mk K.initial.dense ≤ F.lam),
          ∃ hsize : ∀ β : F.Index,
            Cardinal.mk (K.stage (β : InsertionChainIndex F)).Carrier ≤ F.lam,
            ∃ turn : (K.stage ⊤).Carrier ↪ F.Index,
              (∀ (β : F.Index) (x : K.newElements β),
                turn (K.embedding le_top x.val) =
                  τ (β, indexStageSubset F.lam (K.newElements β) (hsize β) x)) ∧
              ∀ x : (K.stage ⊤).Carrier,
                ∃ y : (K.stage (turn x : InsertionChainIndex F)).Carrier,
                  K.embedding le_top y = x ∧
                    ∀ (Q : Type v) (q : ∀ α, (K.stage α).Carrier → Q),
                      (∀ {α β} (h : α ≤ β) (a : (K.stage α).Carrier),
                        q β (K.embedding h a) = q α a) →
                      q (turn x : InsertionChainIndex F) y = q ⊤ x := by
  classical
  obtain ⟨σ, hσ⟩ := exists_pair_reservation F.uncountable
  let o : Set.Iio F.lam.ord ≃o F.Index := Ordinal.ToType.mk
  let τ : (F.Index × F.Index) ↪ F.Index :=
    ((o.symm.toEquiv.prodCongr o.symm.toEquiv).toEmbedding.trans σ).trans
      o.toEquiv.toEmbedding
  have hτ (β ξ : F.Index) : β ≤ τ (β, ξ) := by
    change β ≤ o (σ (o.symm β, o.symm ξ))
    simpa only [OrderIso.apply_symm_apply] using o.monotone (hσ (o.symm β) (o.symm ξ))
  refine ⟨τ, hτ, ?_⟩
  intro K hA0
  obtain ⟨hcard, happears⟩ := K.cardinal_mk_le_and_appears hA0
  let hsize (β : F.Index) := hcard (β : InsertionChainIndex F)
  let e : ((β : F.Index) × K.newElements β) ≃ (K.stage ⊤).Carrier :=
    Equiv.ofBijective _ (K.newElements_final_bijective happears)
  let i : ((β : F.Index) × K.newElements β) ↪ (F.Index × F.Index) :=
    ⟨fun p ↦ (p.1, indexStageSubset F.lam (K.newElements p.1) (hsize p.1) p.2), by
      rintro ⟨β, b⟩ ⟨γ, c⟩ h
      have hβγ : β = γ := congrArg Prod.fst h
      subst γ
      have hbc : b = c :=
        (indexStageSubset F.lam (K.newElements β) (hsize β)).injective
          (congrArg Prod.snd h)
      subst c
      rfl⟩
  let turn : (K.stage ⊤).Carrier ↪ F.Index := e.symm.toEmbedding.trans (i.trans τ)
  refine ⟨hsize, turn, ?_, ?_⟩
  · intro β x
    change τ (i (e.symm (e ⟨β, x⟩))) = _
    rw [e.symm_apply_apply]
    rfl
  · intro x
    let p := e.symm x
    have hp : K.embedding le_top p.2.val = x := e.apply_symm_apply x
    have hβ : (p.1 : InsertionChainIndex F) ≤ (turn x : InsertionChainIndex F) := by
      exact WithTop.coe_le_coe.mpr (hτ p.1
        (indexStageSubset F.lam (K.newElements p.1) (hsize p.1) p.2))
    have hy : K.embedding le_top (K.embedding hβ p.2.val) = x := by
      calc
        K.embedding le_top (K.embedding hβ p.2.val) = K.embedding le_top p.2.val :=
          (congrArg (fun f ↦ f p.2.val) (K.embedding_comp hβ le_top)).symm
        _ = x := hp
    refine ⟨K.embedding hβ p.2.val, hy, ?_⟩
    intro Q q hq
    exact (hq le_top _).symm.trans (congrArg (q ⊤) hy)

end Paper
