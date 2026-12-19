import Paper.Codes.StageOrigin
import Paper.Codes.Similarity

/-!
# Recognizing an initial origin from the outer Base shape

Source: Definition 7.11 and the base case of Proposition 7.14, pp. 49–52,
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w x y

set_option backward.isDefEq.respectTransparency false

/-- The fresh Base shape cannot be a successor insertion shape.
Source: Definition 7.11, pp. 49–50. The outer alphabet constructors are disjoint. -/
theorem stageCodeBase_shape_ne_description {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} {P : StageCodeParameters.{u, v, w} C J}
    {A : CodeAlphabet.{x}} {J₀ : Type y} (includeNode : J₀ → J)
    (a : FiniteCode A J₀) {α : F.Index} (D : StageCodeDescription P α)
    (oldCode : (C.stage (α : InsertionChainIndex F)).dense →
      FiniteCode (stageCodeAlphabet A) J) :
    (Code.finite (stageCodeBase includeNode a)).shape ≠
      (Code.finite (D.code oldCode)).shape := by
  intro h
  let head : FiniteCodeShape (stageCodeAlphabet A) → Option (StageCodeSymbol A)
    | .slot => none
    | .app s _ => some s.val
  have hh := congrArg head (CodeShape.finite.inj h)
  simp [head, stageCodeBase, StageCodeDescription.code, stageCodeInsertion,
    FiniteCode.app, FiniteCode.shape] at hh

namespace StageCodeAssignment

/-- An element whose stage code has a Base shape comes from the initial stage.
Source: Definition 7.11 and Proposition 7.14, pp. 49–52. Classify the element's
origin. Its successor-origin alternative has an insertion shape and is excluded
by disjointness of the outer constructors. -/
theorem initial_origin_of_base_shape
    {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {A : CodeAlphabet.{x}} {J₀ : Type y}
    {includeNode : J₀ → J} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (b : (C.stage β).dense) (a : FiniteCode A J₀)
    (hshape : (Code.finite (assignment.code β hζβ hβδ b)).shape =
      (Code.finite (stageCodeBase includeNode a)).shape) :
    ∃ b₀ : (C.stage ζ).dense, C.codeDenseMap hζβ b₀ = b := by
  rcases assignment.origin β hζβ hβδ b with ⟨b₀, hb₀, _⟩ |
      ⟨α, hζα, hαβ, c, hnew, _, hcode⟩
  · exact ⟨b₀, hb₀⟩
  · rw [hcode] at hshape
    exact (stageCodeBase_shape_ne_description includeNode a
      (assignment.description α hζα (hαβ.trans hβδ) c hnew) _ hshape.symm).elim

end StageCodeAssignment

end Paper
