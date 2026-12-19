import Paper.Codes.Stage
import Paper.Tree.Algebra

/-!
# The source interpretation of stage-code parameters

Source: Section 7.4 and Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`, with Definitions 3.10 and 4.11.

The test algebras are identified with the actual stationary tree algebras,
including their specified generators. Marker and generator-node maps are then
computed by the literal ordinal-block shift. Tags absent from the selected sum
are assigned the root; the sum used by the target contains every stage with a
nonzero insertion in the interval being coded, so that fallback is never used
for a new element's description.
-/

noncomputable section

namespace Paper

universe u

/-- Identification of the test family with the tree family fixed in the paper.

Source: the first sentence of Section 7.4, p. 49. The order isomorphisms identify
Boolean algebras, hence all their Boolean operations. The generator equality
identifies exactly the designated generators, including the root generator.
This allows small carriers for tree algebras whose ordinal presentation lives
in the next universe, as in the proof of Proposition 7.22 on p. 57.
-/
structure InsertionTreeFamily (F : TestFamily.{u}) where
  /-- The cardinal is the fixed `lambda` of the stationary tree family. -/
  cardinal_eq : F.lam = Cardinals.lam.{u}
  /-- The test algebra is the corresponding tree algebra, up to Boolean isomorphism. -/
  factorIso : ∀ α : F.Index,
    (stationaryTree (cast
      (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) cardinal_eq) α)).Algebra ≃o F.E α
  /-- The designated factor generators are exactly the tree generators. -/
  generators_eq : ∀ α : F.Index,
    F.generators α = factorIso α '' Set.range (stationaryTree (cast
      (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) cardinal_eq) α)).generator

namespace InsertionTreeFamily

/-- The corresponding index in the fixed tree family, Section 7.4, p. 49. -/
def index {F : TestFamily.{u}} (D : InsertionTreeFamily F) (α : F.Index) :
    (Cardinals.lam.{u}).ord.ToType :=
  cast (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) D.cardinal_eq) α

/-- The tree `I_alpha` assigned to an insertion stage, Section 7.4, p. 49. -/
def tree {F : TestFamily.{u}} (D : InsertionTreeFamily F) (α : F.Index) :
    Tree (Set.Iio (Cardinals.lam.{u}).ord) :=
  stationaryTree (D.index α)

/-- The actual ordinal tag of this stage, Definition 4.11, p. 26. -/
def tag {F : TestFamily.{u}} (D : InsertionTreeFamily F) (α : F.Index) : Ordinal.{u} :=
  D.index α

/-- Tags permitted in the base representation of a chain restarted at `zeta`.
Source: Definition 7.11, p. 49: only trees with indices strictly below `zeta`. -/
def priorTags {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (ζ : InsertionChainIndex F) : Set (Ordinal.{u}) :=
  {ξ | ∃ α : F.Index, (α : InsertionChainIndex F) < ζ ∧ D.tag α = ξ}

/-- Every earlier tag is below `lambda`, Definition 7.11, p. 49.
Proof: a tag is the ordinal represented by an element of `lambda.ord.ToType`. -/
theorem priorTags_subset {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (ζ : InsertionChainIndex F) : D.priorTags ζ ⊆ Set.Iio (Cardinals.lam.{u}).ord := by
  rintro ξ ⟨α, _, rfl⟩
  exact (D.index α).toOrd.property

/-- The enlarged sum adds exactly the nonzero insertion stages in the interval.
Source: Definition 7.11, p. 49. Neither zero insertions nor stages after `delta`
add a summand. The original tag set is retained in full. -/
def codeTags {F : TestFamily.{u}} (D : InsertionTreeFamily F) (C : InsertionChain F)
    (H₀ : Set (Ordinal.{u})) (ζ δ : InsertionChainIndex F) : Set (Ordinal.{u}) :=
  H₀ ∪ {ξ | ∃ α : F.Index,
    ζ ≤ (α : InsertionChainIndex F) ∧ InsertionChainIndex.succ F α ≤ δ ∧
      (C.successor α).parameters.element ≠ ⊥ ∧ D.tag α = ξ}

/-- The enlarged tag set remains below `lambda`, Definition 7.11, p. 49.
Proof: old tags satisfy the input bound; every new tag is a tree-family index. -/
theorem codeTags_subset {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (H₀ : Set (Ordinal.{u}))
    (hH₀ : H₀ ⊆ Set.Iio (Cardinals.lam.{u}).ord) (ζ δ : InsertionChainIndex F) :
    D.codeTags C H₀ ζ δ ⊆ Set.Iio (Cardinals.lam.{u}).ord := by
  rintro ξ (h | ⟨α, _, _, _, rfl⟩)
  · exact hH₀ h
  · exact (D.index α).toOrd.property

/-- The literal generator node in a retained tagged summand, Definition 7.11, p. 49.
Only the proof of membership changes from the chosen tree-family index to its
ordinal tag; the underlying unshifted node is identical. -/
def summandNode {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (α : F.Index) (hα : D.tag α ∈ H) (v : (D.tree α).Node) :
    (stationarySummands H hH ⟨D.tag α, hα⟩).Node := by
  refine ⟨v.val, ?_⟩
  change v.val ∈ stationaryTree (Ordinal.ToType.mk ⟨D.tag α, hH hα⟩)
  have htag : (⟨D.tag α, hH hα⟩ : Set.Iio (Cardinals.lam.{u}).ord) =
      (D.index α).toOrd := Subtype.ext rfl
  rw [htag, OrderIso.apply_symm_apply]
  exact v.property

end InsertionTreeFamily

/-- The insertion chain uses its preceding dense algebra and its specified generators.

Source: Definitions 7.5–7.6, p. 46, and Definition 7.11, p. 49. These are
agreements implicit in the source construction but absent from the generic
`InsertionChainStep` record. No representation property is assumed here.
-/
def InsertionChain.IsSourceCompatible {F : TestFamily.{u}} (C : InsertionChain F) : Prop :=
  (∀ α : F.Index,
    (C.successor α).parameters.oldDense = (C.stage (α : InsertionChainIndex F)).dense) ∧
  (∀ α : F.Index, (C.successor α).parameters.generators = F.GGenerators α)

namespace InsertionTreeFamily

/-- Stage-code parameters with the actual tree generators and literal node maps.

Source: Definition 7.11, pp. 49–50. For a present tag, the maps are exactly
`stageCodeMarker` and `stageCodeTaggedNode`. For an absent tag they return the
common root; no nonzero insertion being coded may have an absent tag, by the
definition of `codeTags`. This permits zero insertions and initial segments
without adding unused trees to the sum.
-/
def codeParameters {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) :
    StageCodeParameters.{u, u + 1, u + 1} C (stationaryTaggedSum H hH).Node := by
  classical
  exact
    { Node := fun α ↦ (D.tree α).Node
      generator := fun α v ↦ D.factorIso α ((D.tree α).generator v)
      generator_range := fun α ↦ by
        rw [D.generators_eq α]
        exact Set.range_comp' _ _
      marker := fun α ↦ if hα : D.tag α ∈ H then stageCodeMarker H hH ⟨D.tag α, hα⟩
        else (stationaryTaggedSum H hH).root
      taggedNode := fun α v ↦ if hα : D.tag α ∈ H then
        stageCodeTaggedNode H hH ⟨D.tag α, hα⟩ (D.summandNode H hH α hα v)
        else (stationaryTaggedSum H hH).root
      oldDense_eq := hC.1
      generators_eq := hC.2 }

end InsertionTreeFamily

end Paper
