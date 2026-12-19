import Paper.Codes.TreeStageParameters
import Paper.BooleanAlgebra.DenseSubalgebra

/-! # A source-compatible idle insertion step

Source: Definition 7.1 and Proposition 7.21, pp. 42--43, 56--57 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.RelativeStageData

universe u

variable {F : TestFamily.{u}} {C : InsertionChain F}

/-- Zero insertion gives a literal idle step with the specified source algebra and generators.
Source: Definition 7.1 and the padding in Proposition 7.21, pp. 42--43, 56--57.
Proof: use zero parameters and the empty piece family. The zero branch of the insertion is the
old stage and its old map is the identity; maximality at zero is vacuous. -/
theorem exists_idle_step (hC : C.IsSourceCompatible) (S : InsertionStage.{u})
    (hccc : BooleanAlgebra.IsCCC S.Carrier) (hS : IsDenseSubalgebra S.dense) (γ : F.Index) :
    ∃ step : InsertionChainStep S S γ (BoundedLatticeHom.id S.Carrier),
      step.parameters.oldDense = S.dense ∧ step.parameters.generators = F.GGenerators γ := by
  classical
  let p : BooleanInsertionParameters S.Carrier (F.G γ) :=
    { oldDense := S.dense
      oldDense_dense := hS
      ccc := hccc
      nontrivial := (C.successor γ).parameters.nontrivial
      knaster := (C.successor γ).parameters.knaster
      generators := F.GGenerators γ
      generators_generate := by
        rw [← hC.2 γ]
        exact (C.successor γ).parameters.generators_generate
      element := ⊥
      labels := ∅
      pieces := fun n ↦ False.elim n.property
      pieces_mem := fun n ↦ False.elim n.property
      pieces_positive := fun n ↦ False.elim n.property
      pieces_le := fun n ↦ False.elim n.property
      pieces_disjoint := fun n _ _ ↦ False.elim n.property
      pieces_maximal := by
        intro a _ hpos hle
        exact (not_lt_of_ge hle hpos).elim }
  have hstage : (booleanInsertion p).toStage = S := by
    unfold booleanInsertion
    rw [dite_eq_left rfl]
    cases S
    rfl
  refine ⟨⟨p, hstage.symm, ?_⟩, rfl, rfl⟩
  have hp : HEq (booleanInsertion p).old (BoundedLatticeHom.id S.Carrier) := by
    unfold booleanInsertion
    rw [dite_eq_left rfl]
  apply eq_of_heq
  exact hp.symm.trans (eqRec_heq
    (φ := fun T : InsertionStage.{u} ↦ BoundedLatticeHom S.Carrier T.Carrier)
    hstage (booleanInsertion p).old).symm

end Paper.RelativeStageData
