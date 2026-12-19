import Paper.Codes.Stage
import Paper.BooleanAlgebra.InsertionComparison
import Paper.BooleanAlgebra.TermHomCompatibility
import Paper.BooleanAlgebra.RelabelEvaluation

/-! # Zero tests of aligned successor descriptions

Source: Definition 7.11 and the old-entry comparison in Proposition 7.14,
pp. 49–52, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w x

set_option backward.isDefEq.respectTransparency false

/-- Any named insertion piece is an element of the predecessor dense algebra.
Source: Definitions 7.1 and 7.11, pp. 43 and 49. The insertion provides
`pieces_mem`; `oldDense_eq` identifies the two designated old algebras. -/
def StageCodeParameters.pieceDense {F : TestFamily.{u}} {C : InsertionChain F}
    {J : Type v} (P : StageCodeParameters.{u, v, w} C J) (α : F.Index)
    (label : (C.successor α).parameters.labels) : (C.stage (α : _)).dense :=
  ⟨(C.successor α).parameters.pieces label, by
    rw [← P.oldDense_eq α]
    exact (C.successor α).parameters.pieces_mem label⟩

/-- Transport from the displayed insertion carrier to its chain stage
preserves the zero test of a description.
Source: Definition 7.11, p. 49. Eliminate the equality of stage records;
the two zero tests then coincide literally. -/
theorem StageCodeDescription.value_eq_bot_iff
    {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} {α : F.Index}
    (D : StageCodeDescription P α) :
    D.value = ⊥ ↔
      D.term.eval (Sum.elim
        (fun i ↦ (booleanInsertion (C.successor α).parameters).old (D.old i).val)
        (fun j ↦ (booleanInsertion (C.successor α).parameters).old
          ((C.successor α).parameters.pieces (D.label j)) ⊓
          (booleanInsertion (C.successor α).parameters).inserted
            (F.copyInclusion α (D.copy j) (P.generator α (D.node j))))) = ⊥ := by
  have hcast {S T : InsertionStage.{u}} (h : S = T) (a : S.Carrier) :
      (h ▸ a : T.Carrier) = ⊥ ↔ a = ⊥ := by
    cases h
    rfl
  exact hcast (C.successor α).stage_eq.symm _

/-- Descriptions with common syntax and matching old and factor tests
vanish together in their successor stages.

Source: Proposition 7.14, p. 52, applying Lemma 7.13, p. 51.
Proof: rename the combined finite old-and-piece tuple to the sum of the
old and new slot types. Dense-subalgebra inclusion preserves evaluation
and reflects zero. Use the old-dense agreement to apply the insertion
comparison, then remove the carrier transports of the two descriptions.
-/
theorem StageCodeDescription.value_zero_iff_of_matching_tests
    {F : TestFamily.{u}} {C : InsertionChain F} {J : Type v}
    {P : StageCodeParameters.{u, v, w} C J} (α κ : F.Index)
    (hu : (C.successor α).parameters.element ≠ ⊥)
    (hv : (C.successor κ).parameters.element ≠ ⊥)
    {r s : ℕ} (term : BooleanTerm (Fin r ⊕ Fin s))
    (old : Fin r → (C.stage (α : InsertionChainIndex F)).dense)
    (old' : Fin r → (C.stage (κ : InsertionChainIndex F)).dense)
    (label : Fin s → (C.successor α).parameters.labels)
    (label' : Fin s → (C.successor κ).parameters.labels)
    (copy : Fin s → ℕ) (node : Fin s → P.Node α) (node' : Fin s → P.Node κ)
    (hlabel : ∀ j, (label j).val = (label' j).val)
    (hold : ∀ f : BooleanTerm (Fin (r + s)),
      f.eval (Fin.append old (fun j ↦ P.pieceDense α (label j))) = ⊥ ↔
      f.eval (Fin.append old' (fun j ↦ P.pieceDense κ (label' j))) = ⊥)
    (hfactor : ∀ (slots : Finset (Fin s)) (eps : Fin s → Bool),
      slots.inf (fun j ↦ if eps j then P.generator α (node j)
        else (P.generator α (node j))ᶜ) = ⊥ ↔
      slots.inf (fun j ↦ if eps j then P.generator κ (node' j)
        else (P.generator κ (node' j))ᶜ) = ⊥) :
    (StageCodeDescription.mk r s term old label copy node).value = ⊥ ↔
      (StageCodeDescription.mk r s term old' label' copy node').value = ⊥ := by
  let z : Fin r → (C.successor α).parameters.oldDense := fun i ↦
    ⟨(old i).val, by rw [P.oldDense_eq]; exact (old i).property⟩
  let z' : Fin r → (C.successor κ).parameters.oldDense := fun i ↦
    ⟨(old' i).val, by rw [P.oldDense_eq]; exact (old' i).property⟩
  have hlabels (i j : Fin s) : label i = label j ↔ label' i = label' j := by
    rw [Subtype.ext_iff, Subtype.ext_iff, hlabel i, hlabel j]
  have hold' (f : BooleanTerm (Fin r ⊕ Fin s)) :
      f.eval (Sum.elim (fun i ↦ (z i).val)
        (fun j ↦ (C.successor α).parameters.pieces (label j))) = ⊥ ↔
      f.eval (Sum.elim (fun i ↦ (z' i).val)
        (fun j ↦ (C.successor κ).parameters.pieces (label' j))) = ⊥ := by
    have hd := hold (f.relabel (Sum.elim (Fin.castAdd s) (Fin.natAdd r)))
    rw [BooleanTerm.eval_relabel, BooleanTerm.eval_relabel,
      Fin.append_comp_sumElim, Fin.append_comp_sumElim] at hd
    have ha := f.eval_hom (C.stage (α : InsertionChainIndex F)).dense.subtype
      (Sum.elim old (fun j ↦ P.pieceDense α (label j)))
    have hb := f.eval_hom (C.stage (κ : InsertionChainIndex F)).dense.subtype
      (Sum.elim old' (fun j ↦ P.pieceDense κ (label' j)))
    change (f.eval (Sum.elim old (fun j ↦ P.pieceDense α (label j)))).val =
      f.eval (fun i ↦ (Sum.elim old (fun j ↦ P.pieceDense α (label j)) i).val) at ha
    change (f.eval (Sum.elim old' (fun j ↦ P.pieceDense κ (label' j)))).val =
      f.eval (fun i ↦ (Sum.elim old' (fun j ↦ P.pieceDense κ (label' j)) i).val) at hb
    have ea : (fun i ↦ (Sum.elim old (fun j ↦ P.pieceDense α (label j)) i).val) =
        Sum.elim (fun i ↦ (z i).val)
          (fun j ↦ (C.successor α).parameters.pieces (label j)) := by
      ext (i | j) <;> rfl
    have eb : (fun i ↦ (Sum.elim old' (fun j ↦ P.pieceDense κ (label' j)) i).val) =
        Sum.elim (fun i ↦ (z' i).val)
          (fun j ↦ (C.successor κ).parameters.pieces (label' j)) := by
      ext (i | j) <;> rfl
    rw [← ea, ← eb, ← ha, ← hb]
    exact Subtype.coe_inj.trans (hd.trans Subtype.coe_inj.symm)
  rw [StageCodeDescription.value_eq_bot_iff, StageCodeDescription.value_eq_bot_iff]
  exact insertion_zero_iff_of_matching_tests (F.factor α) (F.factor κ)
    (C.successor α).parameters (C.successor κ).parameters
    (bot_lt_iff_ne_bot.mpr hu) (bot_lt_iff_ne_bot.mpr hv)
    term z z' label label' copy (fun j ↦ P.generator α (node j))
    (fun j ↦ P.generator κ (node' j)) hlabels hold' hfactor

end Paper
