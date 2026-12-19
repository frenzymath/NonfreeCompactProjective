import Paper.Codes.Stage
import Paper.Tree.Algebra
import Paper.Tree.QuantifierFreeType

/-!
# The source interpretation of stage-code parameters

Source: `literature/nonfree_tree_algebra_lecture.pdf`, §7.4, Definition 7.11,
printed pp. 49–50, and Definition 4.11, pp. 26–27.

The generic `StageCodeParameters` records syntax and algebraic choices. This
additional structure records the context fixed at the start of §7.4: the factors
are the specified tree algebras, and markers and generator arguments are their
literal images in the stationary tagged sum. No ordinary-representation assertion
is a field. Conditions on new tags are needed only for positive insertions in the
chosen interval; zero insertions retain the existing codes.
-/

noncomputable section

namespace Paper

universe u x y

/-- The bounded ordinal tag corresponding to a test-family index, when its
cardinal is the source's fixed `lambda`. Source: §7.4, p. 49. -/
def stageCodeSourceTag {F : TestFamily.{u}} (hlam : F.lam = Cardinals.lam.{u})
    (α : F.Index) : Set.Iio (Cardinals.lam.{u}).ord :=
  Ordinal.ToType.mk.symm (cast (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) hlam) α)

/-- The source tree at an insertion index. The summand presentation makes the
same node type available with any ambient set of retained tags. Source:
Definitions 4.10–4.11, pp. 26–27, and the first paragraph of §7.4, p. 49. -/
def stageCodeSourceTree {F : TestFamily.{u}} (hlam : F.lam = Cardinals.lam.{u})
    (α : F.Index) : Tree (Set.Iio (Cardinals.lam.{u}).ord) :=
  stationarySummands (Set.Iio (Cardinals.lam.{u}).ord) (fun _ h ↦ h)
    (stageCodeSourceTag hlam α)

/-- Interpret the final index as `lambda` and every other stage as its ordinal
tag. This expresses the older-tag condition on a restarted base alphabet in
Definition 7.11, p. 49. -/
def stageCodeSourceBound {F : TestFamily.{u}} (hlam : F.lam = Cardinals.lam.{u})
    (β : InsertionChainIndex F) : Ordinal.{u} :=
  match β with
  | none => (Cardinals.lam.{u}).ord
  | some α => (stageCodeSourceTag hlam α).val

/-- The literal source interpretation omitted from the generic stage-code data.

Source: Definition 7.11 and its context, §7.4, pp. 49–50, using Definitions
3.10 and 4.11. The node and algebra equivalences permit the universe-small
carriers used by `TestFamily`, without changing any generator or equation.
The old inclusion is fixed on the root and every shifted summand node; its
quantifier-free type property is the consequence of Definition 4.11 and
Proposition 3.7 explicitly used on p. 50. The active-tag fields impose the
actual ordinal-block maps, so equality and sibling order recover stage order.
There is no hypothesis about Boolean equations on the final dense algebra.
-/
structure StageCodeSourceCompatibility {F : TestFamily.{u}} (C : InsertionChain F)
    (hlam : F.lam = Cardinals.lam.{u}) (ζ δ : InsertionChainIndex F)
    (H₀ H : Set (Ordinal.{u}))
    (hH₀ : H₀ ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (includeNode : (stationaryTaggedSum H₀ hH₀).Node →
      (stationaryTaggedSum H hH).Node)
    (P : StageCodeParameters.{u, u + 1, y} C (stationaryTaggedSum H hH).Node) where
  /-- The enlarged tagged sum retains the whole base support. -/
  oldTags_subset : H₀ ⊆ H
  /-- The base sum uses only tags strictly below the restart stage. -/
  oldTags_lt : ∀ ξ ∈ H₀, ξ < stageCodeSourceBound hlam ζ
  /-- The literal inclusion fixes the common root. -/
  include_root : includeNode (stationaryTaggedSum H₀ hH₀).root =
    (stationaryTaggedSum H hH).root
  /-- On each old summand the inclusion is the same literal ordinal shift. -/
  include_tagged : ∀ (ξ : H₀) (η : (stationarySummands H₀ hH₀ ξ).Node),
    includeNode (stageCodeTaggedNode H₀ hH₀ ξ η) =
      stageCodeTaggedNode H hH ⟨ξ.val, oldTags_subset ξ.property⟩ η
  /-- The old inclusion preserves and reflects equality of finite tuple types. -/
  include_types : ∀ {n : ℕ} (a b : Fin n → (stationaryTaggedSum H₀ hH₀).Node),
    Tree.qftp a = Tree.qftp b ↔
      Tree.qftp (fun i ↦ includeNode (a i)) = Tree.qftp (fun i ↦ includeNode (b i))
  /-- The chosen generator names are exactly the nodes of the source tree. -/
  nodeEquiv : ∀ α, P.Node α ≃ (stageCodeSourceTree hlam α).Node
  /-- Each test factor is the corresponding source tree algebra. -/
  algebraEquiv : ∀ α, (stageCodeSourceTree hlam α).Algebra ≃o F.E α
  /-- The equivalences identify the specified node generators themselves. -/
  generator_eq : ∀ α η, P.generator α η =
    algebraEquiv α ((stageCodeSourceTree hlam α).generator (nodeEquiv α η))
  /-- Include every summand actually inserted in this interval. -/
  activeTag_mem : ∀ α : F.Index, ζ ≤ (α : InsertionChainIndex F) →
    InsertionChainIndex.succ F α ≤ δ → (C.successor α).parameters.element ≠ ⊥ →
      (stageCodeSourceTag hlam α).val ∈ H
  /-- A positive insertion uses precisely the marker `(lambda * alpha)`. -/
  marker_eq : ∀ (α : F.Index) (hζ : ζ ≤ (α : InsertionChainIndex F))
    (hδ : InsertionChainIndex.succ F α ≤ δ)
    (hu : (C.successor α).parameters.element ≠ ⊥),
    P.marker α = stageCodeMarker H hH
      ⟨(stageCodeSourceTag hlam α).val, activeTag_mem α hζ hδ hu⟩
  /-- A positive insertion uses precisely the tagged image of its tree node. -/
  taggedNode_eq : ∀ (α : F.Index) (hζ : ζ ≤ (α : InsertionChainIndex F))
    (hδ : InsertionChainIndex.succ F α ≤ δ)
    (hu : (C.successor α).parameters.element ≠ ⊥) (η : P.Node α),
    P.taggedNode α η = stageCodeTaggedNode H hH
      ⟨(stageCodeSourceTag hlam α).val, activeTag_mem α hζ hδ hu⟩ (nodeEquiv α η)

end Paper
