import Paper.Codes.BaseSimilarity
import Paper.Codes.StageOrigin
import Paper.BooleanAlgebra.CodeZeroTest

/-!
# Ordinary stage codes on an interval with no new dense elements

Source: Definition 7.11, printed pp. 49–50, and the base case and embedding
reduction of Proposition 7.14, p. 52, in
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.StageCodeAssignment

universe u v w x y

/-- If every final dense element is retained from the base, the stage codes
remain ordinary. Source: Proposition 7.14's base case, p. 52. Proof: choose
base representatives of both tuples. Retention identifies their final codes
with Base codes; Base similarity reflection and initial ordinariness transfer
the zero test. The injective dense embedding reflects that test at the final
stage. Equality follows from the symmetric-difference zero criterion. -/
theorem isOrdinary_of_base_surjective
    {F : TestFamily.{u}} {C : InsertionChain F}
    {L₀ : Set (Ordinal.{v})} {I₀ : Tree L₀}
    {L : Set (Ordinal.{w})} {I : Tree L} {A : CodeAlphabet.{x}}
    {P : StageCodeParameters.{u, w + 1, y} C I.Node}
    {includeNode : I₀.Node → I.Node}
    {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A I₀.Node}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a)))
    (hroot : includeNode I₀.root = I.root)
    (htypes : ∀ {n : ℕ} (a b : Fin n → I₀.Node),
      Tree.qftp (includeNode ∘ a) = Tree.qftp (includeNode ∘ b) →
        Tree.qftp a = Tree.qftp b)
    (hsurj : Function.Surjective (C.codeDenseMap hζδ)) :
    CodeRepresentation.IsOrdinary
      (fun a : (C.stage δ).dense ↦ Code.finite (assignment.code δ hζδ le_rfl a)) := by
  classical
  apply (CodeRepresentation.isOrdinary_iff_zero_tests _).mpr
  intro n a b h t
  let a₀ : Fin n → (C.stage ζ).dense := fun i ↦ Classical.choose (hsurj (a i))
  let b₀ : Fin n → (C.stage ζ).dense := fun i ↦ Classical.choose (hsurj (b i))
  have ha : ∀ i, C.codeDenseMap hζδ (a₀ i) = a i :=
    fun i ↦ Classical.choose_spec (hsurj (a i))
  have hb : ∀ i, C.codeDenseMap hζδ (b₀ i) = b i :=
    fun i ↦ Classical.choose_spec (hsurj (b i))
  have hca : (fun i ↦ Code.finite (assignment.code δ hζδ le_rfl (a i))) =
      (fun i ↦ Code.finite (stageCodeBase includeNode (initialCode (a₀ i)))) := by
    funext i
    rw [← ha i, assignment.retain ζ δ le_rfl hζδ le_rfl, assignment.base_code]
  have hcb : (fun i ↦ Code.finite (assignment.code δ hζδ le_rfl (b i))) =
      (fun i ↦ Code.finite (stageCodeBase includeNode (initialCode (b₀ i)))) := by
    funext i
    rw [← hb i, assignment.retain ζ δ le_rfl hζδ le_rfl, assignment.base_code]
  rw [hca, hcb] at h
  have hbase := stageCodeBase_similar_reflect includeNode hroot htypes _ _ h
  have hz := (CodeRepresentation.isOrdinary_iff_zero_tests
    (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a))).mp hinitial a₀ b₀ hbase t
  have hza : t.eval a = ⊥ ↔ t.eval a₀ = ⊥ := by
    simpa only [ha] using C.codeDenseMap_eval_eq_bot_iff hζδ a₀ t
  have hzb : t.eval b = ⊥ ↔ t.eval b₀ = ⊥ := by
    simpa only [hb] using C.codeDenseMap_eval_eq_bot_iff hζδ b₀ t
  exact hza.trans (hz.trans hzb.symm)

/-- An interval consisting of zero insertions has ordinary stage codes.
Source: Definition 7.11's idle-insertion convention, pp. 49–50, and Proposition
7.14's base case, p. 52. Proof: the origin classification gives a base origin
or a genuinely new successor origin. The latter would require a nonzero
insertion and contradicts the hypothesis. Thus the base dense map is surjective
and the preceding theorem applies. This includes limits and the empty interval. -/
theorem isOrdinary_of_zero_insertions
    {F : TestFamily.{u}} {C : InsertionChain F}
    {L₀ : Set (Ordinal.{v})} {I₀ : Tree L₀}
    {L : Set (Ordinal.{w})} {I : Tree L} {A : CodeAlphabet.{x}}
    {P : StageCodeParameters.{u, w + 1, y} C I.Node}
    {includeNode : I₀.Node → I.Node}
    {ζ δ : InsertionChainIndex F} {hζδ : ζ ≤ δ}
    {initialCode : (C.stage ζ).dense → FiniteCode A I₀.Node}
    (assignment : StageCodeAssignment C P A includeNode ζ δ hζδ initialCode)
    (hinitial : CodeRepresentation.IsOrdinary
      (fun a : (C.stage ζ).dense ↦ Code.finite (initialCode a)))
    (hroot : includeNode I₀.root = I.root)
    (htypes : ∀ {n : ℕ} (a b : Fin n → I₀.Node),
      Tree.qftp (includeNode ∘ a) = Tree.qftp (includeNode ∘ b) →
        Tree.qftp a = Tree.qftp b)
    (hzero : ∀ (α : F.Index), ζ ≤ (α : InsertionChainIndex F) →
      InsertionChainIndex.succ F α ≤ δ → (C.successor α).parameters.element = ⊥) :
    CodeRepresentation.IsOrdinary
      (fun a : (C.stage δ).dense ↦ Code.finite (assignment.code δ hζδ le_rfl a)) := by
  apply assignment.isOrdinary_of_base_surjective hinitial hroot htypes
  intro a
  rcases C.dense_origin ζ δ hζδ a with hbase | ⟨α, hζα, hαδ, b, hnew, _⟩
  · exact hbase
  · exact (P.element_ne_bot_of_new b hnew (hzero α hζα hαδ)).elim

end Paper.StageCodeAssignment
