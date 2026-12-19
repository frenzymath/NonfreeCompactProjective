import Paper.Codes.TreeStageParameters
import Paper.Tree.ShiftTypes
import Paper.Tree.CellTypeTransfer

/-!
# Type and signed-product tests for literal stage parameters

Source: Definition 7.11, pp. 49–50, and the copied-factor comparison in
Proposition 7.14, p. 52, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w

set_option backward.isDefEq.respectTransparency false

namespace InsertionTreeFamily

/-- Present-tag generator maps preserve the complete parameter-free tree type.
Source: Definition 4.11, pp. 26–27, and Proposition 7.14, p. 52. Apply
literal shift invariance; `summandNode` changes only membership proofs. -/
theorem codeParameters_taggedNode_qftp {F : TestFamily.{u}} (D : InsertionTreeFamily F)
    (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (alpha : F.Index) (halpha : D.tag alpha ∈ H)
    {ι : Type v} (a : ι → (D.tree alpha).Node) :
    Tree.qftp a = Tree.qftp ((D.codeParameters C hC H hH).taggedNode alpha ∘ a) := by
  classical
  apply TaggedSum.qftp_shift (Cardinals.lam.{u}).ord H ⟨D.tag alpha, halpha⟩ _ ?_ a
  intro x
  simp only [codeParameters, dite_eq_left halpha, stageCodeTaggedNode]
  rfl

/-- Similar tagged node lists give identical signed-product zero tests in
their actual test factors, even when the two stages differ.

Source: Proposition 7.14, copied-factor comparison, p. 52, using Lemma 3.14.
Reflect each literal shift on quantifier-free types, apply the tree-algebra
signed-product theorem, and transport finite meets, complements and zero
through the factor order isomorphisms. Empty products, repeated nodes, and
opposite signs on the same node are all allowed. -/
theorem codeParameters_signedProduct_zero_iff {F : TestFamily.{u}}
    (D : InsertionTreeFamily F) (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (alpha beta : F.Index) (halpha : D.tag alpha ∈ H) (hbeta : D.tag beta ∈ H)
    {ι : Type v} (a : ι → (D.tree alpha).Node) (b : ι → (D.tree beta).Node)
    (h : Tree.qftp ((D.codeParameters C hC H hH).taggedNode alpha ∘ a) =
      Tree.qftp ((D.codeParameters C hC H hH).taggedNode beta ∘ b))
    {κ : Type w} [Fintype κ] (s : κ → ι) (eps : κ → Bool) :
    (Finset.univ.inf (fun k ↦ if eps k then
      (D.codeParameters C hC H hH).generator alpha (a (s k)) else
      ((D.codeParameters C hC H hH).generator alpha (a (s k)))ᶜ)) = ⊥ ↔
    (Finset.univ.inf (fun k ↦ if eps k then
      (D.codeParameters C hC H hH).generator beta (b (s k)) else
      ((D.codeParameters C hC H hH).generator beta (b (s k)))ᶜ)) = ⊥ := by
  classical
  have htype : Tree.qftp a = Tree.qftp b :=
    (D.codeParameters_taggedNode_qftp C hC H hH alpha halpha a).trans
      (h.trans (D.codeParameters_taggedNode_qftp C hC H hH beta hbeta b).symm)
  have hcell := Tree.signedProduct_zero_iff_of_qftp_eq (D.tree alpha) (D.tree beta)
    a b htype s eps
  have hmap (gamma : F.Index) (c : ι → (D.tree gamma).Node) :
      (D.factorIso gamma) (Finset.univ.inf (fun k ↦ if eps k then
        (D.tree gamma).generator (c (s k)) else ((D.tree gamma).generator (c (s k)))ᶜ)) =
      Finset.univ.inf (fun k ↦ if eps k then
        (D.codeParameters C hC H hH).generator gamma (c (s k)) else
        ((D.codeParameters C hC H hH).generator gamma (c (s k)))ᶜ) := by
    rw [map_finset_inf]
    congr 1
    funext k
    dsimp only [Function.comp_apply]
    by_cases hk : eps k = true
    · rw [ite_eq_left hk, ite_eq_left hk]
      rfl
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact map_compl' (D.factorIso gamma) _
  rw [← hmap alpha a, ← hmap beta b]
  have hzero (gamma : F.Index) (z : (D.tree gamma).Algebra) :
      D.factorIso gamma z = ⊥ ↔ z = ⊥ := by
    constructor
    · intro hz
      exact (D.factorIso gamma).injective (hz.trans (map_bot _).symm)
    · rintro rfl
      exact map_bot _
  exact (hzero alpha _).trans (hcell.trans (hzero beta _).symm)

/-- The same factor comparison applies to any selected finite set of inputs,
as required for the piece/copy filters in Lemma 7.13.
Source: Proposition 7.14, p. 52, and Lemma 7.13, p. 51. Index the preceding
finite-product comparison by the subtype of selected positions and remove
the attachment. Empty filters and repeated selected nodes remain allowed. -/
theorem codeParameters_signedProduct_finset_zero_iff {F : TestFamily.{u}}
    (D : InsertionTreeFamily F) (C : InsertionChain F) (hC : C.IsSourceCompatible)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    (alpha beta : F.Index) (halpha : D.tag alpha ∈ H) (hbeta : D.tag beta ∈ H)
    {ι : Type v} (a : ι → (D.tree alpha).Node) (b : ι → (D.tree beta).Node)
    (h : Tree.qftp ((D.codeParameters C hC H hH).taggedNode alpha ∘ a) =
      Tree.qftp ((D.codeParameters C hC H hH).taggedNode beta ∘ b))
    {κ : Type w} (slots : Finset κ) (s : κ → ι) (eps : κ → Bool) :
    (slots.inf (fun k ↦ if eps k then
      (D.codeParameters C hC H hH).generator alpha (a (s k)) else
      ((D.codeParameters C hC H hH).generator alpha (a (s k)))ᶜ)) = ⊥ ↔
    (slots.inf (fun k ↦ if eps k then
      (D.codeParameters C hC H hH).generator beta (b (s k)) else
      ((D.codeParameters C hC H hH).generator beta (b (s k)))ᶜ)) = ⊥ := by
  classical
  have ht := D.codeParameters_signedProduct_zero_iff C hC H hH alpha beta halpha hbeta
    a b h (fun k : slots ↦ s k.val) (fun k : slots ↦ eps k.val)
  rw [Finset.univ_eq_attach] at ht
  have ha := Finset.inf_attach slots (fun k ↦ if eps k then
    (D.codeParameters C hC H hH).generator alpha (a (s k)) else
    ((D.codeParameters C hC H hH).generator alpha (a (s k)))ᶜ)
  have hb := Finset.inf_attach slots (fun k ↦ if eps k then
    (D.codeParameters C hC H hH).generator beta (b (s k)) else
    ((D.codeParameters C hC H hH).generator beta (b (s k)))ᶜ)
  rw [ha, hb] at ht
  exact ht

end InsertionTreeFamily

end Paper
