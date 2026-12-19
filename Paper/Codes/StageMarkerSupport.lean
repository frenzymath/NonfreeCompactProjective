import Paper.Codes.StageBirth
import Paper.Codes.StageMarkerOrder

/-!
# Finite marker addresses outside Base and their actual stage origins

Source: the finite-marker induction in Proposition 7.14, p. 52, with the
retention convention of Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w x y

set_option backward.isDefEq.respectTransparency false

/-- The finite set of insertion-marker paths outside Base, determined only
by a shape. Source: Proposition 7.14, p. 52. Base stops the traversal; an
insertion contributes its first argument and all recursively marked children.
Original-symbol applications are traversed without adding a marker. -/
def FiniteCodeShape.stageMarkerPaths {A : CodeAlphabet.{u}} :
    FiniteCodeShape (stageCodeAlphabet A) → Finset (List ℕ)
  | .slot => ∅
  | .app symbol inputs =>
      match symbol.val with
      | .base => ∅
      | .original _ => Finset.univ.biUnion
          (fun i ↦ (inputs i).stageMarkerPaths.image (fun p ↦ i.val :: p))
      | .insertion _ _ _ _ => insert [0] (Finset.univ.biUnion
          (fun i ↦ (inputs i).stageMarkerPaths.image (fun p ↦ i.val :: p)))

/-- The finite collection of marked addresses in a finite tuple of stage codes.
Source: the induction measure in Proposition 7.14, p. 52. Tuple indices keep
occurrences in different code blocks distinct; only Base stops the traversal. -/
def stageCodeTupleMarkerSlots {A : CodeAlphabet.{u}} {J : Type v} {n : ℕ}
    (a : Fin n → FiniteCode (stageCodeAlphabet A) J) : Finset (Fin n × List ℕ) :=
  Finset.univ.biUnion fun i ↦ (a i).shape.stageMarkerPaths.image (fun p ↦ (i, p))

/-- A tuple marker slot is exactly a marked path in its own code block.
Source: Proposition 7.14, p. 52. Expand the finite union and its ordered-pair image. -/
@[simp] theorem mem_stageCodeTupleMarkerSlots {A : CodeAlphabet.{u}} {J : Type v} {n : ℕ}
    (a : Fin n → FiniteCode (stageCodeAlphabet A) J) (p : Fin n × List ℕ) :
    p ∈ stageCodeTupleMarkerSlots a ↔ p.2 ∈ (a p.1).shape.stageMarkerPaths := by
  rcases p with ⟨i, q⟩
  simp [stageCodeTupleMarkerSlots]

/-- Shape equality identifies the full finite set of marker addresses.
Source: Proposition 7.14, p. 52. The marker traversal reads only the shape. -/
theorem stageCodeTupleMarkerSlots_eq_of_shape_eq
    {A : CodeAlphabet.{u}} {J : Type v} {K : Type w} {n : ℕ}
    (a : Fin n → FiniteCode (stageCodeAlphabet A) J)
    (b : Fin n → FiniteCode (stageCodeAlphabet A) K)
    (h : ∀ i, (a i).shape = (b i).shape) :
    stageCodeTupleMarkerSlots a = stageCodeTupleMarkerSlots b := by
  ext p
  simp only [mem_stageCodeTupleMarkerSlots, h]

/-- No marked path remains precisely for an element retained from the base.
Source: the zero-marker endpoint of Proposition 7.14, p. 52. A Base wrapper
stops the traversal. The other origin alternative has an outer insertion and
therefore contains its marker path `[0]`, even when all other blocks are empty. -/
theorem StageCodeAssignment.stageMarkerPaths_eq_empty_iff
    {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {A : CodeAlphabet.{x}} {J₀ : Type y}
    {includeNode : J₀ → J} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (a : (C.stage β).dense) :
    (assignment.code β hζβ hβδ a).shape.stageMarkerPaths = ∅ ↔
      ∃ b : (C.stage ζ).dense, C.codeDenseMap hζβ b = a := by
  constructor
  · intro h
    rcases assignment.origin β hζβ hβδ a with ⟨b, hb, _⟩ |
      ⟨α, hζα, hαβ, b, hnew, _, hcode⟩
    · exact ⟨b, hb⟩
    · have hm : [0] ∈ (assignment.code β hζβ hβδ a).shape.stageMarkerPaths := by
        simp [hcode, StageCodeDescription.code, stageCodeInsertion, FiniteCode.app,
          FiniteCode.shape, FiniteCodeShape.stageMarkerPaths]
      rw [h] at hm
      exact (Finset.notMem_empty _ hm).elim
  · rintro ⟨b, rfl⟩
    rw [assignment.retain ζ β le_rfl hζβ hβδ, assignment.base_code]
    rfl

/-- Every marked path in an actual assigned code reads the literal parameter
of a nonzero insertion strictly before the current stage.

Source: Proposition 7.14, p. 52, and Definition 7.11, pp. 49–50.
Induct on the current stage and classify the element's origin. A Base code
has no marked paths. At a new successor origin the first path reads its own
marker and newness forces the insertion to be nonzero. All remaining marked
paths enter old-input or piece codes; their current stage is the predecessor,
strictly below the original current stage, so induction applies. Marker and
generator arguments are node codes and have no recursively marked paths.
Retention carries the resulting stage bounds through later stages, including
limits and zero insertions. -/
theorem StageCodeAssignment.stageMarker_origin
    {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {A : CodeAlphabet.{x}} {J₀ : Type y}
    {includeNode : J₀ → J} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A J₀}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    (a : (C.stage β).dense) (path : List ℕ)
    (hpath : path ∈ (assignment.code β hζβ hβδ a).shape.stageMarkerPaths) :
    ∃ (α : F.Index), ζ ≤ (α : InsertionChainIndex F) ∧
      InsertionChainIndex.succ F α ≤ β ∧
      (C.successor α).parameters.element ≠ ⊥ ∧
      (assignment.code β hζβ hβδ a).shape.parameterAt
        (assignment.code β hζβ hβδ a).parameterList path = some (P.marker α) := by
  induction β using WellFoundedLT.induction generalizing path with
  | ind β ih =>
    rcases assignment.origin β hζβ hβδ a with ⟨b, _, hcode⟩ |
      ⟨α, hζα, hαβ, b, hnew, _, hcode⟩
    · simp only [hcode, stageCodeBase, FiniteCode.app, FiniteCode.shape,
        FiniteCodeShape.stageMarkerPaths, Finset.notMem_empty] at hpath
    · let d := assignment.description α hζα (hαβ.trans hβδ) b hnew
      let oldCode := assignment.code (α : InsertionChainIndex F) hζα
        ((Order.le_succ (α : InsertionChainIndex F)).trans (hαβ.trans hβδ))
      have hc : assignment.code β hζβ hβδ a = d.code oldCode := hcode
      rw [hc]
      rw [hc] at hpath
      simp only [StageCodeDescription.code, stageCodeInsertion, FiniteCode.app,
        FiniteCode.shape, FiniteCodeShape.stageMarkerPaths, Finset.mem_insert,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hpath
      rcases hpath with rfl | ⟨i, q, hq, rfl⟩
      · refine ⟨α, hζα, hαβ, P.element_ne_bot_of_new b hnew, ?_⟩
        simp [StageCodeDescription.code, stageCodeInsertion, FiniteCode.app,
          FiniteCode.shape, FiniteCode.parameterList, FiniteCodeShape.parameterAt,
          FiniteCode.node, Fin.append, stageCodeAlphabet, StageCodeSymbol.arity,
          Fin.addCases]
      · have halt : (α : InsertionChainIndex F) < β :=
          (StageCodeBirth.proper_lt_succ α).trans_le hαβ
        have sub (z : (C.stage (α : InsertionChainIndex F)).dense)
            (j : Fin ((stageCodeAlphabet A).arity
              (.insertion d.oldCount d.newCount d.term d.pairs)))
            (hj : (Fin.append (fun _ : Fin 1 ↦ FiniteCode.node (P.marker α))
              (Fin.append (fun k ↦ oldCode (d.old k))
                (Fin.append (fun k ↦ oldCode (d.piece k))
                  (fun k ↦ FiniteCode.node (P.taggedNode α (d.node k)))))) j = oldCode z)
            (hq : q ∈ (oldCode z).shape.stageMarkerPaths) :
            ∃ (γ : F.Index), ζ ≤ (γ : InsertionChainIndex F) ∧
              InsertionChainIndex.succ F γ ≤ β ∧
              (C.successor γ).parameters.element ≠ ⊥ ∧
              (d.code oldCode).shape.parameterAt (d.code oldCode).parameterList
                (j.val :: q) = some (P.marker γ) := by
          obtain ⟨γ, hζγ, hγα, hpos, hp⟩ := ih _ halt hζα
            ((Order.le_succ (α : InsertionChainIndex F)).trans (hαβ.trans hβδ)) z q hq
          refine ⟨γ, hζγ, hγα.trans (Order.le_succ _) |>.trans hαβ, hpos, ?_⟩
          change (FiniteCodeShape.parameterAt
            (FiniteCode.shape (FiniteCode.app _ _)) (FiniteCode.parameterList _) _) = _
          simp only [FiniteCode.app, FiniteCode.shape, FiniteCode.parameterList,
            FiniteCodeShape.parameterAt, dite_eq_left j.isLt]
          change (oldCode z).shape.parameterAt (oldCode z).parameterList q = _ at hp
          rw [← hj] at hp
          exact hp
        induction i using Fin.addCases with
        | left i =>
          simp [Fin.append, FiniteCode.node, FiniteCode.shape,
            FiniteCodeShape.stageMarkerPaths] at hq
        | right i =>
          induction i using Fin.addCases with
          | left i =>
            apply sub (d.old i) _ (by simp) (by simpa using hq)
          | right i =>
            induction i using Fin.addCases with
            | left i =>
              apply sub (d.piece i) _ (by simp) (by simpa using hq)
            | right i =>
              simp [FiniteCode.node, FiniteCode.shape,
                FiniteCodeShape.stageMarkerPaths] at hq

end Paper
