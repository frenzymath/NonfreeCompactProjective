import Paper.Codes.StageMarkerSupport
import Paper.Codes.TreeStageParameters

/-!
# Literal stage lists at corresponding marked addresses

Source: Proposition 7.14, p. 52, with Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.InsertionTreeFamily

universe u v w x

set_option backward.isDefEq.respectTransparency false

/-- Ordinal tags have exactly the same strict order as chain predecessor indices.
Source: the literal index convention of Definition 7.11, pp. 49–50.
The family-cardinal equality transports the index unchanged, and the canonical
ordinal presentation is an order isomorphism. -/
theorem tag_lt_tag_iff {F : TestFamily.{u}} (D : InsertionTreeFamily F) (α β : F.Index) :
    D.tag α < D.tag β ↔ α < β := by
  have hcast {κ ν : Cardinal.{u}} (h : κ = ν) (a b : κ.ord.ToType) :
      cast (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) h) a <
        cast (congrArg (fun κ : Cardinal.{u} ↦ κ.ord.ToType) h) b ↔ a < b := by
    cases h
    rfl
  exact (Ordinal.ToType.mk.symm.lt_iff_lt).trans (hcast D.cardinal_eq α β)

/-- A marked address reads the literal marker of an active stage in the interval.
Source: Proposition 7.14, p. 52. The generic marker-origin theorem supplies
an earlier nonzero insertion. Active-tag membership makes the parameter map
take its literal branch. The successful raw slot lookup also removes padding. -/
theorem codeParameters_marker_origin {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    {A : CodeAlphabet.{v}} {J₀ : Type w} {includeNode : J₀ → (stationaryTaggedSum H hH).Node}
    {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C (D.codeParameters C hC H hH) A
      includeNode ζ δ hζδ initialCode)
    (hactive : ∀ α : F.Index, ζ ≤ (α : InsertionChainIndex F) →
      InsertionChainIndex.succ F α ≤ δ → (C.successor α).parameters.element ≠ ⊥ →
        D.tag α ∈ H)
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (a : (C.stage β).dense) (path : List ℕ)
    (hpath : path ∈ (assignment.code β hζβ hβδ a).shape.stageMarkerPaths) :
    ∃ (α : F.Index), ζ ≤ (α : InsertionChainIndex F) ∧
      InsertionChainIndex.succ F α ≤ β ∧ (C.successor α).parameters.element ≠ ⊥ ∧
      ∃ hα : D.tag α ∈ H,
        (Code.finite (assignment.code β hζβ hβδ a)).parameterAt (0, false, path) =
          stageCodeMarker H hH ⟨D.tag α, hα⟩ := by
  classical
  obtain ⟨α, hζα, hαβ, hpos, hread⟩ := assignment.stageMarker_origin β hζβ hβδ a path hpath
  have hα := hactive α hζα (hαβ.trans hβδ) hpos
  refine ⟨α, hζα, hαβ, hpos, hα, ?_⟩
  simp only [Code.parameterAt, Code.shape, Code.parameterList, CodeShape.parameterAt,
    ↓reduceDIte, id_eq, hread]
  simp only [codeParameters, dite_eq_left hα]

/-- Corresponding marked positions in similar assigned-code tuples are literal
marker lists with the same joint type.

Source: the stage-pattern identification in Proposition 7.14, p. 52. Shape
equality makes every selected marker address valid on both sides. The preceding
origin theorem supplies literal markers in the selected sum. Restrict the
original joint type along these same code addresses, retaining all repetitions.
The selected name type may be empty or infinite; finite marker sets are a special case. -/
theorem exists_marker_lists_of_similar {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    {A : CodeAlphabet.{v}} {J₀ : Type w} {includeNode : J₀ → (stationaryTaggedSum H hH).Node}
    {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C (D.codeParameters C hC H hH) A
      includeNode ζ δ hζδ initialCode)
    (hactive : ∀ α : F.Index, ζ ≤ (α : InsertionChainIndex F) →
      InsertionChainIndex.succ F α ≤ δ → (C.successor α).parameters.element ≠ ⊥ →
        D.tag α ∈ H)
    (β γ : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (hζγ : ζ ≤ γ) (hγδ : γ ≤ δ)
    {n : ℕ} (a : Fin n → (C.stage β).dense) (b : Fin n → (C.stage γ).dense)
    (hsim : CodeTupleSimilarFin
      (fun i ↦ Code.finite (assignment.code β hζβ hβδ (a i)))
      (fun i ↦ Code.finite (assignment.code γ hζγ hγδ (b i))))
    {κ : Type x} (select : κ → Fin n × List ℕ)
    (hselect : ∀ k, (select k).2 ∈
      (assignment.code β hζβ hβδ (a (select k).1)).shape.stageMarkerPaths) :
    ∃ x y : κ → H,
      (∀ k,
        (Code.finite (assignment.code β hζβ hβδ (a (select k).1))).parameterAt
          (0, false, (select k).2) = stageCodeMarker H hH (x k) ∧
        (Code.finite (assignment.code γ hζγ hγδ (b (select k).1))).parameterAt
          (0, false, (select k).2) = stageCodeMarker H hH (y k)) ∧
      Tree.qftp (fun k ↦ stageCodeMarker H hH (x k)) =
        Tree.qftp (fun k ↦ stageCodeMarker H hH (y k)) := by
  classical
  have ha (k : κ) : ∃ xi : H,
      (Code.finite (assignment.code β hζβ hβδ (a (select k).1))).parameterAt
        (0, false, (select k).2) = stageCodeMarker H hH xi := by
    obtain ⟨α, _, _, _, hα, hr⟩ := D.codeParameters_marker_origin C hC H hH
      assignment hactive β hζβ hβδ (a (select k).1) (select k).2 (hselect k)
    exact ⟨⟨D.tag α, hα⟩, hr⟩
  have hb (k : κ) : ∃ xi : H,
      (Code.finite (assignment.code γ hζγ hγδ (b (select k).1))).parameterAt
        (0, false, (select k).2) = stageCodeMarker H hH xi := by
    have hpath : (select k).2 ∈
        (assignment.code γ hζγ hγδ (b (select k).1)).shape.stageMarkerPaths := by
      rw [← CodeShape.finite.inj (hsim.1 (select k).1)]
      exact hselect k
    obtain ⟨α, _, _, _, hα, hr⟩ := D.codeParameters_marker_origin C hC H hH
      assignment hactive γ hζγ hγδ (b (select k).1) (select k).2 hpath
    exact ⟨⟨D.tag α, hα⟩, hr⟩
  choose x hx using ha
  choose y hy using hb
  refine ⟨x, y, fun k ↦ ⟨hx k, hy k⟩, ?_⟩
  have ht := hsim.qftp_selected_parameters
    (fun k ↦ ((select k).1, (0, false, (select k).2)))
  simpa only [hx, hy] using ht

end Paper.InsertionTreeFamily
