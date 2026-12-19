import Paper.Codes.SourceStageOrdinary
import Paper.BooleanAlgebra.CountableCodeRepresentation
import Paper.BooleanAlgebra.FiniteIntervalCodeRepresentation
import Paper.BooleanAlgebra.TreeStageCodeRepresentation
import Paper.BooleanAlgebra.ComplementaryIntervalRestart
import Paper.BooleanAlgebra.DenseCodeIsomorphism
import Paper.BooleanAlgebra.InsertionChainIndexFacts

/-!
# Finite codes in the interval omitting one insertion

Source: the construction in the proof of Proposition 7.21, printed pp. 56–57
of `literature/nonfree_tree_algebra_lecture.pdf`, before the completion extension
and application of Proposition 5.1.
-/

namespace Paper

universe u

/-- The positive complementary interval has a dense subalgebra with finite
ordinary codes over the stationary tagged sum omitting the chosen factor.

Source: Proposition 7.21, printed pp. 56–57 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof, with the completion-extension step deliberately excluded. Identify old
stages with their images only along the specified injective chain maps. Put
`c = ¬u_gamma` at stage `gamma`, and transport it to each later stage. Boolean
homomorphisms preserve complement, so its final value is exactly the displayed
interval bound. Positivity of the final value reflects back to the old value.

Give every element of the countable initial dense algebra its own nullary
symbol, using `CodeRepresentation.exists_finite_ordinary_of_countable`. Build
stage codes through `gamma`, retaining old codes, using finite descriptions
of new successor elements from the closure defining the inserted dense algebra,
and at limits assigning the code from an earlier stage. At a successor choose
an expression only for an element not already in the old image; thus retention
is consistent. At a limit the union clause supplies an earlier occurrence, and
compatibility of embeddings and retention makes its chosen code independent of
which occurrence is used. The equalities in `hchain` identify the old dense
algebra and copied tree generators required by these descriptions. The algebra
isomorphisms in `hTree` supply their actual tree-node interpretations. Use the
literal stage markers and shifted nodes of Definition 4.11, so these data satisfy
`StageCodeSourceCompatibility`. Proposition 7.14, in its source-compatible form,
then gives ordinary finite codes on the dense algebra at `gamma`. Their tags
are strictly below `gamma`. The literal inclusion of this smaller tagged sum
into `J_gamma` fixes its root and ordinal blocks, preserves restrictions and
tree predicates, and hence preserves and reflects finite tuple types. The old
codes are therefore ordinary also when read over `J_gamma`.

At `gamma`, the old bound satisfies `c ∧ u_gamma = 0`. Lemma 7.19 identifies
the successor interval with the old interval, with exactly the restricted old
map. Lemma 7.17 supplies a dense subalgebra `D_(gamma+1)` in this interval with
finite ordinary codes over the same tree, including when `c` is outside the
old dense algebra. Its finite alphabet extension remains countable.

For every later successor `alpha`, restrict the complete stage to the image
of `c`, with insertion point `v = c ∧ u_alpha`. If `v = 0`, Lemma 7.19 gives
the old interval and retain its dense algebra and codes. If `v > 0`, choose a
maximal disjoint family of positive elements of the current dense algebra below
`v`. This family is countable by ccc of the interval. Definition 7.1 and
Proposition 7.3 give the next dense algebra and the old embedding. Lemma 7.19
identifies its complete carrier and old map with the actual next interval.
All these identifications commute with the earlier interval embeddings.

At a limit `delta > gamma+1` take the union of the earlier dense images. This
is a Boolean subalgebra because a finite set of inputs lies at one earlier
stage. It is dense: for positive `x ≤ c` in `C_delta`, choose positive
`a ∈ A_delta` below `x`. The original chain's union condition puts `a` at an
earlier stage `beta`; increase `beta` if necessary so that `gamma+1 ≤ beta`.
The transported elements `a` and `c` both belong there. Injectivity reflects
`a ≤ c`, and density of `D_beta` in its interval gives positive `d ≤ a ≤ x`.
The same argument applies to the final stage. Completeness and this density
identify each limit interval as the completion of that union.

To fit the bundled full-chain API, pad the reconstructed chain below
`gamma+1` by the constant interval stage with dense algebra `D_(gamma+1)`,
identity maps and zero insertions. Its codes are used only from `gamma+1`
onward; no earlier padding step contributes a parameter. Apply the
source-compatible form of Proposition 7.14 to these restarted stage codes. Their initial tags are below `gamma`, and their new tags are strictly
above `gamma`. The omitted insertion has contributed no node. Successors keep
all older subcodes, and each limit code has already occurred earlier. Thus all
codes are finite over exactly `J_gamma`, and are ordinary on the final dense
subalgebra. The alphabet is still in universe `u`: its base symbols are the
initial algebra's elements, and each later enlargement uses only countable
finite-term metadata. This is the asserted `D`, `A`, and `ρ`.
-/
theorem complementary_interval_finite_code_representation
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
    ⊥ < (uγFinal)ᶜ →
      ∃ (D : BooleanSubalgebra (BooleanInterval (uγFinal)ᶜ))
        (A : CodeAlphabet.{u})
        (ρ : CodeRepresentation.Assignment
          (omittedStationaryTree (cast
            (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) γ)) A D),
        IsDenseSubalgebra D ∧ CodeRepresentation.IsOrdinary ρ ∧
          ∀ d : D, (ρ d).IsFinite := by
  classical
  dsimp only
  intro hpositive
  let D : InsertionTreeFamily F :=
    { cardinal_eq := hlam
      factorIso := fun α ↦ Classical.choose (hTree α)
      generators_eq := fun α ↦ Classical.choose_spec (hTree α) }
  let z : InsertionChainIndex F := InsertionChainIndex.zero F
  have : Countable (chain.stage z).dense := by
    change Countable (chain.stage (↑(InsertionChainIndex.zero F))).dense
    rw [chain.stage_zero]
    exact hA0.to_subtype
  let hEmpty : (∅ : Set (Ordinal.{u})) ⊆ D.priorTags z := Set.empty_subset _
  obtain ⟨A₀, c₀, hc₀, hfin₀⟩ := CodeRepresentation.exists_finite_ordinary_of_countable
    (stationaryTaggedSum ∅ (hEmpty.trans (D.priorTags_subset z))) (chain.stage z).dense
  have hTags₀ : D.codeTags chain ∅ z (γ : InsertionChainIndex F) ⊆
      D.priorTags (γ : InsertionChainIndex F) := by
    rintro ξ (hξ | ⟨α, _, hα, _, rfl⟩)
    · exact hξ.elim
    · exact ⟨α, (Order.lt_succ_iff_ne_top.mpr WithTop.coe_ne_top).trans_le hα, rfl⟩
  obtain ⟨rγ, hrγ⟩ := exists_finite_ordinary_stage_codes_in D chain hchain z γ
    (InsertionChainIndex.zero_le F _) ∅ hEmpty A₀ c₀ hc₀ hfin₀
    (D.priorTags γ) (D.priorTags_subset γ) hTags₀
  have hc : ⊥ < (chain.successor γ).parameters.elementᶜ := by
    apply bot_lt_iff_ne_bot.mpr
    intro hzero
    apply ne_of_gt hpositive
    have he := congrArg
      (chain.embedding (α := (γ : InsertionChainIndex F)) (β := ⊤) le_top) hzero
    simpa only [map_compl', map_bot] using he
  obtain ⟨S, Y, _, _, cS, _, _, _, _, _, _, _, _, hS, hcS, hfinS⟩ :=
    finite_interval_code_representation (chain.stage γ).dense (chain.stage_dense γ)
      (fun a ↦ Code.finite (rγ a)) hrγ (fun _ ↦ trivial)
      (chain.successor γ).parameters.elementᶜ hc
  obtain ⟨R, e, hR, hseed⟩ := exists_complementary_interval_restart chain hchain γ S hS
  let ζ := InsertionChainIndex.succ F γ
  have hbase : ∃ c : CodeRepresentation.Assignment
      (stationaryTaggedSum (D.priorTags γ) (D.priorTags_subset γ)) Y (R.stage ζ).dense,
      CodeRepresentation.IsOrdinary c ∧ ∀ a, (c a).IsFinite := by
    change ∃ c : CodeRepresentation.Assignment
        (stationaryTaggedSum (D.priorTags γ) (D.priorTags_subset γ)) Y
        (R.stage (InsertionChainIndex.succ F γ)).dense,
      CodeRepresentation.IsOrdinary c ∧ ∀ a, (c a).IsFinite
    rw [hseed]
    exact ⟨cS, hcS, hfinS⟩
  obtain ⟨cbase, hcbase, hfinbase⟩ := hbase
  have hprior : D.priorTags (γ : InsertionChainIndex F) ⊆ D.priorTags ζ := by
    rintro ξ ⟨α, hα, rfl⟩
    exact ⟨α, hα.trans (Order.lt_succ_iff_ne_top.mpr WithTop.coe_ne_top), rfl⟩
  have htag : Function.Injective D.tag := by
    intro α β h
    have hi : D.index α = D.index β :=
      Ordinal.ToType.mk.symm.injective (Subtype.ext h)
    exact (Equiv.cast (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) D.cardinal_eq)).injective hi
  have hTags : D.codeTags R (D.priorTags γ) ζ ⊤ ⊆ omittedTags (D.index γ) := by
    rintro ξ (hξ | ⟨α, hα, _, _, rfl⟩)
    · rcases hξ with ⟨α, hα, rfl⟩
      refine ⟨(D.index α).toOrd.property, ?_⟩
      intro he
      have ha : α = γ := htag he
      subst α
      exact lt_irrefl _ hα
    · refine ⟨(D.index α).toOrd.property, ?_⟩
      intro he
      have ha : α = γ := htag he
      subst α
      exact (not_le_of_gt (Order.lt_succ_iff_ne_top.mpr WithTop.coe_ne_top)) hα
  obtain ⟨r, hr⟩ := exists_finite_ordinary_stage_codes_in D R hR ζ ⊤ le_top
    (D.priorTags γ) hprior Y cbase hcbase hfinbase
    (omittedTags (D.index γ)) (omittedTags_subset _) hTags
  obtain ⟨T, cT, hT, hcT, hfinT⟩ := CodeRepresentation.exists_dense_representation_of_orderIso
    e (R.stage ⊤).dense (R.stage_dense ⊤) (fun a ↦ Code.finite (r a)) hr (fun _ ↦ trivial)
  exact ⟨T, stageCodeAlphabet Y, cT, hT, hcT, hfinT⟩

end Paper
