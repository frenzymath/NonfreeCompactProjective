import Paper.BooleanAlgebra.InsertionChainNormalization
import Paper.BooleanAlgebra.ComplementaryIntervalFiniteCodes
import Paper.BooleanAlgebra.DenseCodeExtension
import Paper.BooleanAlgebra.CCCEmbedding
import Targets.TreeAlgebraExclusion

/-!
# Omission in a complementary interval

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.21,
Section 7.6, pages 55--57.

The statement below uses an order isomorphism to identify the abstract test-family
entry at a stage with the stationary tree algebra `BA(I_gamma)`.  Its image of the
tree generators is required to be the specified generating set of the test-family
entry.  This is the precise way to express the paper's fixed family while retaining
the independently bundled `TestFamily` and `InsertionChain` definitions.
-/

open scoped Cardinal

namespace Paper

universe u

/--
The source-faithful corrected form of Proposition 7.21. The two equalities in
`hchain` are part of what the paper calls an insertion chain: at a successor the
insertion uses the preceding dense algebra and the generating set fixed in
Definition 7.5. The old declaration above is retained because frozen statements
cannot be edited; this new declaration is the target binding after the review
correction.

Proof from the paper: set `c = ¬u_gamma`. If `c = 0`, the target interval is
trivial while the assigned tree algebra is nontrivial. Otherwise, stop before the
omitted factor, code the countable initial dense algebra, and apply Proposition
7.14 through the omitted stage using only lower tags. Lemma 7.19 identifies the
interval after that insertion with the old interval. Continue at later stages with
insertion points `c ∧ u_alpha`, retaining the finite-code dense algebra when this
is zero and applying Definition 7.1 and Proposition 7.3 when it is positive. At
limits take the directed union. Proposition 7.14 and Lemma 7.15 then give an
ordinary representation of the final interval, finite on a dense subalgebra, over
`J_gamma`; Proposition 5.1 rules out an embedding of `BA(I_gamma)`.

Source: Proposition 7.21 and its proof, `literature/nonfree_tree_algebra_lecture.pdf`,
printed pages 56--57.
-/
theorem treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible
    {F : TestFamily.{u}}
    (hlam : F.lam = Cardinals.lam.{u})
    (hTree : ∀ γ : F.Index,
      ∃ e : Tree.Algebra (stationaryTree (cast
          (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ)) ≃o F.E γ,
        F.generators γ = e '' Set.range (Tree.generator
          (stationaryTree (cast
            (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ))))
    (chain : InsertionChain F)
    (hchain :
      (∀ α : F.Index,
        (chain.successor α).parameters.oldDense =
          (chain.stage (α : InsertionChainIndex F)).dense) ∧
      (∀ α : F.Index,
        (chain.successor α).parameters.generators = F.GGenerators α))
    (hA0 : Set.Countable (chain.initial.dense : Set chain.initial.Carrier))
    (γ : F.Index) :
    let uγ : (chain.stage (γ : InsertionChainIndex F)).Carrier :=
      (chain.successor γ).parameters.element
    let uγFinal : (chain.stage (⊤ : InsertionChainIndex F)).Carrier :=
      chain.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top uγ
    ¬ ∃ f : BoundedLatticeHom
        (Tree.Algebra (stationaryTree (cast
          (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ)))
        (BooleanInterval (uγFinal)ᶜ),
      Function.Injective f := by
  classical
  dsimp only
  let c := (chain.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
    (chain.successor γ).parameters.element)ᶜ
  obtain ⟨e, _⟩ := hTree γ
  have : Nontrivial (Tree.Algebra (stationaryTree (cast
      (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ))) :=
    e.symm.injective.nontrivial
  by_cases hc : c = ⊥
  · rintro ⟨f, hf⟩
    apply top_ne_bot (hf ?_)
    rw [map_top, map_bot]
    exact Subtype.ext hc
  · obtain ⟨D, A, ρ, hD, hρ, hfinite⟩ :=
      complementary_interval_finite_code_representation hlam hTree chain hchain hA0 γ
        (bot_lt_iff_ne_bot.mpr hc)
    have hccc : BooleanAlgebra.IsCCC D :=
      BooleanAlgebra.isCCC_of_injective_inf_bot
        (fun a : D ↦ ((a : BooleanInterval c) : (chain.stage ⊤).Carrier))
        (Subtype.val_injective.comp Subtype.val_injective) rfl (fun _ _ ↦ rfl)
        (chain.stage_ccc ⊤)
    obtain ⟨cHat, hord, _, hfin⟩ :=
      CodeRepresentation.exists_extension_from_dense_subalgebra D hD hccc ρ hfinite hρ
    exact no_embedding_of_ordinaryRepresentation
      (cast (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ) A cHat hord D hD hfin

/-- The tree algebra assigned to an insertion stage cannot embed into the final
complete algebra below the complement of that stage's insertion element.

Source: Proposition 7.21 in `literature/nonfree_tree_algebra_lecture.pdf`,
Section 7.6, pages 55--57.

The cardinal equality `hlam` identifies the test-family index with the fixed
cardinal used by `stationaryTree`.  The hypothesis `hTree` says, for every stage,
that the supplied test algebra is order-isomorphic to the corresponding `BA(I_gamma)`
and that its designated generators are exactly the images of the tree generators.
An order isomorphism between Boolean algebras preserves the Boolean operations, so
this is the algebraic identification used in the paper.

The initial dense algebra is required to be countable.  For a stage `gamma`, the
insertion point is the `element` field in the successor step of the chain.  It is
transported to the final stage by the compatible chain embedding, and the target
interval is the relative Boolean interval below its complement.

Proof from the paper.  Put `c = not u_gamma`.  If `c = 0`, the interval below `c`
is the one-element Boolean algebra, while the tree algebra is nontrivial by the
tree-generator construction, so no embedding exists.  Assume `c > 0`.  Stop the
chain immediately before the omitted factor and give every element of the
countable initial algebra a distinct nullary code.  Apply the ordinary stage-code
construction through stage `gamma`, using only tags below `gamma`; the tagged-sum
inclusion lets those codes be read over the sum with the `gamma`-tree omitted.
At stage `gamma`, `c meet u_gamma = 0`, so the interval-restriction lemma identifies
the interval after insertion with the old interval.  The finite-code interval lemma
supplies a dense algebra there, still using only the same tags, whether or not `c`
already belongs to the preceding dense algebra.

Continue through later successor stages.  Restrict the insertion at stage `alpha` to
`c meet u_alpha`; when this is positive, the one-insertion properties give the new
dense algebra and preserve all old finite codes, while when it is zero the preceding
dense algebra is retained.  At a limit stage take the union of the preceding dense
algebras.  Given a positive element of the final interval, density gives a positive
old element below it, and the union condition places that element at an earlier
stage; density at that earlier stage then supplies a positive element below the
original one.

Apply the stage-code proposition to this restarted chain.  Its finite codes use tags
below `gamma` from the first interval stage and, at later stages, tags below `gamma`
or strictly above `gamma`; hence every code uses only the omitted tagged sum.  Extend
the representation to the completion by the completion-code lemma, remaining finite
on the restarted dense algebra.  If an embedding of `BA(I_gamma)` into the final
interval existed, density would give a nonzero dense element below the image of every
branch generator.  These witnesses have finite codes over the omitted tagged sum,
whereas images of finite generators have codes in the interval.  The code-exclusion
criterion therefore contradicts the existence of the embedding.
-/
theorem treeAlgebra_not_embeddable_complementary_interval {F : TestFamily.{u}}
    (hlam : F.lam = Cardinals.lam.{u})
    (hTree : ∀ γ : F.Index,
      ∃ e : Tree.Algebra (stationaryTree (cast
          (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ)) ≃o F.E γ,
        F.generators γ = e '' Set.range (Tree.generator
          (stationaryTree (cast
            (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ))))
    (chain : InsertionChain F)
    (hA0 : Set.Countable (chain.initial.dense : Set chain.initial.Carrier))
    (γ : F.Index) :
    let uγ : (chain.stage (γ : InsertionChainIndex F)).Carrier :=
      (chain.successor γ).parameters.element
    let uγFinal : (chain.stage (⊤ : InsertionChainIndex F)).Carrier :=
      chain.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top uγ
    ¬ ∃ f : BoundedLatticeHom
        (Tree.Algebra (stationaryTree (cast
          (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ)))
        (BooleanInterval (uγFinal)ᶜ),
      Function.Injective f := by
  classical
  dsimp only
  obtain ⟨K, e, hinit, hold, hgen, hmap, helem⟩ :=
    chain.exists_sourceCompatible_normalization
  have hK0 : Set.Countable (K.initial.dense : Set K.initial.Carrier) := by
    rw [hinit]
    exact hA0
  have hno := treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible
    hlam hTree K ⟨hold, hgen⟩ hK0 γ
  dsimp only at hno
  let u := K.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
    (K.successor γ).parameters.element
  have hu : e ⊤ u = chain.embedding
      (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
        (chain.successor γ).parameters.element := by
    change e ⊤ (K.embedding le_top (K.successor γ).parameters.element) = _
    rw [hmap, helem]
  have hc : e ⊤ uᶜ = (chain.embedding
      (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
        (chain.successor γ).parameters.element)ᶜ := by
    rw [map_compl', hu]
  let d : BooleanInterval uᶜ ≃o BooleanInterval
      (chain.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
        (chain.successor γ).parameters.element)ᶜ := by
    rw [← hc]
    exact (e ⊤).Iic uᶜ
  rintro ⟨f, hf⟩
  apply hno
  let g : BoundedLatticeHom
      (BooleanInterval (chain.embedding
        (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top
          (chain.successor γ).parameters.element)ᶜ) (BooleanInterval uᶜ) :=
    { toFun := d.symm
      map_sup' := d.symm.map_sup
      map_inf' := d.symm.map_inf
      map_top' := d.symm.map_top
      map_bot' := d.symm.map_bot }
  exact ⟨g.comp f, d.symm.injective.comp hf⟩

end Paper
