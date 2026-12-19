import Paper.Codes.TreeStageParameters
import Paper.BooleanAlgebra.DenseSubalgebra

/-! # Padding a reconstructed chain with idle insertions

Source: the zero case of Definition 7.1 and Definition 7.6, pp. 42--43 and
46--49 of `literature/nonfree_tree_algebra_lecture.pdf`, as used to express
the chain started in Proposition 7.21 as a full insertion chain.
-/

namespace Paper

universe u

/-- Any complete ccc stage with a dense algebra admits a constant full chain
using exactly the specified factor generators, including a trivial stage.

Source: the idle insertion of Definition 7.1, used to pad the restart of
Proposition 7.21 before its seed stage.

Proof: at every stage use the given pair, and for every embedding use the
identity. At each successor take zero insertion parameters with empty labels,
the given dense algebra, and the specified generators. Factor nontriviality,
Knaster and generation come from the source-compatible input chain. Maximality
of the empty family at zero is vacuous. The idle output is literally the old
pair and its old map is the identity. At a nonzero limit choose any smaller
index, which exists since a successor limit is not minimal; use the same dense
element as its representative. All other chain equations are identity laws. -/
theorem exists_constant_sourceCompatible_chain {F : TestFamily.{u}}
    (C : InsertionChain F) (hC : C.IsSourceCompatible) (S : InsertionStage.{u})
    (hccc : BooleanAlgebra.IsCCC S.Carrier) (hdense : IsDenseSubalgebra S.dense) :
    ∃ R : InsertionChain F, R.IsSourceCompatible ∧
      (∀ α, R.stage α = S) ∧ ∀ γ, (R.successor γ).parameters.element = ⊥ := by
  classical
  let p (γ : F.Index) : BooleanInsertionParameters S.Carrier (F.G γ) :=
    { oldDense := S.dense
      oldDense_dense := hdense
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
  have hstage (γ : F.Index) : (booleanInsertion (p γ)).toStage = S := by
    unfold booleanInsertion
    rw [dite_eq_left rfl]
    cases S
    rfl
  let step (γ : F.Index) : InsertionChainStep S S γ (BoundedLatticeHom.id S.Carrier) := by
    refine ⟨p γ, (hstage γ).symm, ?_⟩
    have hp : HEq (booleanInsertion (p γ)).old (BoundedLatticeHom.id S.Carrier) := by
      unfold booleanInsertion
      rw [dite_eq_left rfl]
    apply eq_of_heq
    exact hp.symm.trans (eqRec_heq
      (φ := fun T : InsertionStage.{u} ↦ BoundedLatticeHom S.Carrier T.Carrier)
      (hstage γ) (booleanInsertion (p γ)).old).symm
  let R : InsertionChain F :=
    { initial := S
      stage := fun _ ↦ S
      stage_zero := rfl
      stage_ccc := fun _ ↦ hccc
      stage_dense := fun _ ↦ hdense
      embedding := fun _ ↦ BoundedLatticeHom.id S.Carrier
      embedding_injective := fun _ ↦ Function.injective_id
      embedding_id := fun _ ↦ rfl
      embedding_comp := fun _ _ ↦ rfl
      embedding_dense := fun _ _ ha ↦ ha
      successor := step
      limit_union := by
        intro δ hδ a ha
        obtain ⟨α, hαδ⟩ := not_isMin_iff.mp hδ.not_isMin
        exact ⟨α, hαδ, a, ha, rfl⟩ }
  exact ⟨R, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Paper
