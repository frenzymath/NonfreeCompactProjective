import Paper.Codes.BaseSimilarity
import Paper.Codes.StageBaseOrigin
import Paper.Codes.DenseEquationTransfer

/-!
# The initial-origin case of stage-code ordinariness

Source: the zero-marker case of Proposition 7.14, p. 52, using the retention
equations of Definition 7.11, pp. 49–50, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w x y

set_option backward.isDefEq.respectTransparency false

namespace StageCodeAssignment

/-- If one of two similar stage-code tuples is retained from the initial stage,
then every finite Boolean equation has the same answer on the two tuples.

Source: the zero-marker case in the proof of Proposition 7.14, p. 52.
Choose initial representatives for the first tuple. Retention identifies its
codes with Base wrappers. Similarity and the origin classification force the
second tuple to have initial representatives too. Reflect similarity through
Base and the type-preserving tree inclusion, apply initial ordinariness, and
transport the equation along the injective stage maps. Empty tuples and
repetitions are included throughout. -/
theorem equation_iff_of_initial_origin
    {F : TestFamily.{u}} {C : InsertionChain F}
    {L₀ : Set (Ordinal.{v})} {I₀ : Tree L₀}
    {L : Set (Ordinal.{w})} {I : Tree L}
    {P : StageCodeParameters.{u, w + 1, y} C I.Node} {A : CodeAlphabet.{x}}
    {includeNode : I₀.Node → I.Node} {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A I₀.Node}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (hroot : includeNode I₀.root = I.root)
    (htypes : ∀ {n : ℕ} (a b : Fin n → I₀.Node),
      Tree.qftp (includeNode ∘ a) = Tree.qftp (includeNode ∘ b) →
        Tree.qftp a = Tree.qftp b)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a)))
    (β : InsertionChainIndex F) (hζβ : ζ ≤ β) (hβδ : β ≤ δ)
    {n : ℕ} (a b : Fin n → (C.stage β).dense)
    (hsim : CodeTupleSimilarFin
      (fun i ↦ Code.finite (assignment.code β hζβ hβδ (a i)))
      (fun i ↦ Code.finite (assignment.code β hζβ hβδ (b i))))
    (ha : ∀ i, ∃ a₀ : (C.stage ζ).dense, C.codeDenseMap hζβ a₀ = a i)
    (t t' : FiniteBooleanTerm n) :
    t.eval a = t'.eval a ↔ t.eval b = t'.eval b := by
  classical
  choose a₀ ha₀ using ha
  have hca (i : Fin n) : assignment.code β hζβ hβδ (a i) =
      stageCodeBase includeNode (initialCode (a₀ i)) := by
    rw [← ha₀ i, assignment.retain ζ β le_rfl hζβ hβδ, assignment.base_code]
  have hb : ∀ i, ∃ b₀ : (C.stage ζ).dense, C.codeDenseMap hζβ b₀ = b i := by
    intro i
    apply assignment.initial_origin_of_base_shape β hζβ hβδ (b i) (initialCode (a₀ i))
    exact (hsim.1 i).symm.trans (congrArg (fun c ↦ (Code.finite c).shape) (hca i))
  choose b₀ hb₀ using hb
  have hcb (i : Fin n) : assignment.code β hζβ hβδ (b i) =
      stageCodeBase includeNode (initialCode (b₀ i)) := by
    rw [← hb₀ i, assignment.retain ζ β le_rfl hζβ hβδ, assignment.base_code]
  have hbase : CodeTupleSimilarFin
      (fun i ↦ Code.finite (stageCodeBase includeNode (initialCode (a₀ i))))
      (fun i ↦ Code.finite (stageCodeBase includeNode (initialCode (b₀ i)))) := by
    simpa only [hca, hcb] using hsim
  have hold := stageCodeBase_similar_reflect includeNode hroot htypes
    (fun i ↦ initialCode (a₀ i)) (fun i ↦ initialCode (b₀ i)) hbase
  have heq := hinitial a₀ b₀ hold t t'
  have hae : a = fun i ↦ C.codeDenseMap hζβ (a₀ i) := (funext ha₀).symm
  have hbe : b = fun i ↦ C.codeDenseMap hζβ (b₀ i) := (funext hb₀).symm
  rw [hae, hbe, C.codeDenseMap_eval_eq_iff, C.codeDenseMap_eval_eq_iff]
  exact heq

end StageCodeAssignment

end Paper
