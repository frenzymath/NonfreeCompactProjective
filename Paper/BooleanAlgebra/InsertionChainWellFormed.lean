import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.BooleanSubalgebra
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.CompletionTheorem
import Paper.BooleanAlgebra.ContinuousRegularUnion
import Paper.BooleanAlgebra.DenseCCCJoins
import Paper.BooleanAlgebra.CompletionExtension
import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.ChainConditions
import Paper.BooleanAlgebra.InsertionProperties
import Paper.BooleanAlgebra.OrderDensity
import Paper.BooleanAlgebra.Regular

/-!
# Well-formed insertion chains

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.3, Lemma 7.10,
and the insertion-chain construction after Lemma 7.10, pp. 44--49.

The theorem below records the existence statement used by the later construction.  The
chain data themselves are defined in `Paper.BooleanAlgebra.InsertionChain`; this module adds
the complete-embedding and regularity conclusions for all stage maps.
-/

universe u

namespace Paper

/-- The dense-subalgebra map induced by a stage embedding.

`InsertionChain.embedding_dense` supplies the subtype-membership proof; all Boolean operations
are inherited from the ambient bounded lattice hom and verified by subtype extensionality. -/
def InsertionChain.denseEmbedding {F : TestFamily.{u}} (K : InsertionChain F)
    {α β : InsertionChainIndex F} (h : α ≤ β) :
    BoundedLatticeHom (K.stage α).dense (K.stage β).dense :=
  { toFun := fun a => ⟨K.embedding h a, K.embedding_dense h a a.property⟩
    map_sup' := fun a b => by
      apply Subtype.ext
      change K.embedding h ((a : (K.stage α).Carrier) ⊔ (b : (K.stage α).Carrier)) =
        K.embedding h (a : (K.stage α).Carrier) ⊔ K.embedding h (b : (K.stage α).Carrier)
      exact map_sup (K.embedding h) (a : (K.stage α).Carrier) (b : (K.stage α).Carrier)
    map_inf' := fun a b => by
      apply Subtype.ext
      change K.embedding h ((a : (K.stage α).Carrier) ⊓ (b : (K.stage α).Carrier)) =
        K.embedding h (a : (K.stage α).Carrier) ⊓ K.embedding h (b : (K.stage α).Carrier)
      exact map_inf (K.embedding h) (a : (K.stage α).Carrier) (b : (K.stage α).Carrier)
    map_top' := by
      apply Subtype.ext
      change K.embedding h (⊤ : (K.stage α).Carrier) = (⊤ : (K.stage β).Carrier)
      exact map_top (K.embedding h)
    map_bot' := by
      apply Subtype.ext
      change K.embedding h (⊥ : (K.stage α).Carrier) = (⊥ : (K.stage β).Carrier)
      exact map_bot (K.embedding h) }

/-- The properties supplied by Proposition 7.3 and the limit construction.

A chain already carries complete ccc stages, order-dense designated subalgebras, successor
insertions, and compatible injective stage maps.  `IsWellFormed` adds precisely the remaining
conclusions used later: every stage map preserves arbitrary joins, and every inclusion of one
dense stage into a later dense stage is regular. -/
def InsertionChain.IsWellFormed {F : TestFamily.{u}} (K : InsertionChain F) : Prop :=
  (∀ {α β : InsertionChainIndex F} (h : α ≤ β),
    BooleanAlgebra.IsJoinPreservingEmbedding (K.embedding h)) ∧
    (∀ {α β : InsertionChainIndex F} (h : α ≤ β),
      BooleanAlgebra.IsRegularEmbedding (K.denseEmbedding h))

/-- Existence of the well-formed insertion recursion through `lambda`.

Source: Proposition 7.3, Lemma 7.10, and the construction following Lemma 7.10 in
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 44--49.

Given a test family and an order-dense Boolean subalgebra `A₀` of a nontrivial complete ccc
Boolean algebra `C₀`, there is an `InsertionChain` beginning with exactly `(A₀,C₀)` and satisfying
`InsertionChain.IsWellFormed`.  The source proof is by transfinite recursion.  At zero use the
input pair.  At a successor choose the insertion point in the current complete algebra and use
Proposition 7.3: the resulting stage is complete and ccc, its generated subalgebra is order
dense, the old map is a join-preserving embedding, and the old dense inclusion is regular.
Compose the old map with all maps from earlier stages to obtain the compatible maps at the new
stage.  At a nonzero limit take the directed union of the earlier dense algebras.  Lemma 7.10
gives ccc and regularity for this union; choose its completion by Proposition 6.5.  Lemma 6.12
extends each regular dense inclusion uniquely to a join-preserving embedding of completions.
Uniqueness makes the direct extension equal to every two-step composite.  Thus all stages through
`lambda`, including a final limit, have the stated properties.  The construction only asserts
join preservation for maps between chain stages; it makes no claim about maps to an external
complete Boolean algebra. -/
theorem exists_wellFormedInsertionChain
    (F : TestFamily.{u}) {C₀ : Type u} [CompleteBooleanAlgebra C₀] [Nontrivial C₀]
    (A₀ : BooleanSubalgebra C₀) (hA₀ : IsOrderDense A₀.carrier)
    (hC₀ : BooleanAlgebra.IsCCC C₀) :
    ∃ K : InsertionChain F,
      K.initial =
          ({ Carrier := C₀
             completeBooleanAlgebra := inferInstance
             dense := A₀ } : InsertionStage) ∧
        K.IsWellFormed := by
  classical
  let S : InsertionStage :=
    { Carrier := C₀
      completeBooleanAlgebra := inferInstance
      dense := A₀ }
  have hG_nontriv : ∀ γ : F.Index, Nontrivial (F.G γ) := by
    intro γ
    let q := F.factor γ
    let f : ∀ i : ℕ, BoundedLatticeHom (F.E γ) (F.E γ) := fun _ => BoundedLatticeHom.id _
    obtain ⟨g, hg, huniq⟩ := q.isCoproduct.universal f
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    simpa using congrArg g h
  have hG_knaster : ∀ γ : F.Index, IsKnaster (F.G γ) := by
    intro γ
    exact isKnaster_of_countable_coproduct (F.factor γ).inclusion
      (F.factor γ).isCoproduct (fun _ => F.knaster γ)
  let R := {T : InsertionStage //
      BooleanAlgebra.IsCCC T.Carrier ∧ IsOrderDense T.dense.carrier ∧ T = S}
  let d0 : R := ⟨S, hC₀, hA₀, rfl⟩
  let mkP : ∀ (r : R) (γ : F.Index),
      BooleanInsertionParameters r.1.Carrier (F.G γ) := fun r γ =>
    { oldDense := r.1.dense
      oldDense_dense := r.2.2.1
      ccc := r.2.1
      nontrivial := hG_nontriv γ
      knaster := hG_knaster γ
      generators := Set.univ
      generators_generate := by
        apply top_unique
        intro x hx
        exact BooleanSubalgebra.subset_closure (by trivial)
      element := ⊥
      labels := ∅
      pieces := fun n => False.elim n.property
      pieces_mem := by intro n; exact False.elim n.property
      pieces_positive := by intro n; exact False.elim n.property
      pieces_le := by intro n; exact False.elim n.property
      pieces_disjoint := by
        intro m n hmn
        exact False.elim m.property
      pieces_maximal := by
        intro a ha hpos hle
        exact False.elim (not_lt_of_ge hle hpos) }
  let recD : ∀ α : InsertionChainIndex F, R := fun α =>
    SuccOrder.limitRecOn α
      (motive := fun _ => R)
      (fun _ _ => d0)
      (fun α hα r => by
        induction α using WithTop.recTopCoe with
        | top => exact (hα isMax_top).elim
        | coe γ =>
          let p := mkP r γ
          exact ⟨(booleanInsertion p).toStage,
          (booleanInsertion_properties p).1,
          (booleanInsertion_properties p).2.2.1,
          by
            have hi : (booleanInsertion p).toStage = r.1 := by
              unfold booleanInsertion
              rw [dif_pos rfl]
              rfl
            exact hi.trans r.2.2.2⟩)
      (fun δ hδ ih => d0)
  have hsucc : ∀ γ : F.Index,
      (recD (InsertionChainIndex.succ F γ)).1 =
        (booleanInsertion (mkP (recD (γ : InsertionChainIndex F)) γ)).toStage := by
    intro γ
    have hγ : ¬ IsMax (γ : InsertionChainIndex F) :=
      not_isMax_of_lt (WithTop.coe_lt_top γ)
    simp only [recD, InsertionChainIndex.succ]
    rw [
      SuccOrder.limitRecOn_succ_of_not_isMax _ _ _ hγ]
    rfl
  let hStage : ∀ α : InsertionChainIndex F, (recD α).1 = S :=
    fun α => (recD α).2.2.2
  let transportId : ∀ {A B : InsertionStage}, A = S → B = S →
      BoundedLatticeHom A.Carrier B.Carrier := by
    intro A B eA eB
    let fA : BoundedLatticeHom A.Carrier S.Carrier :=
      Eq.recOn eA.symm (BoundedLatticeHom.id S.Carrier)
    exact Eq.recOn eB.symm fA
  let emb : ∀ {α β : InsertionChainIndex F}, α ≤ β →
      BoundedLatticeHom (recD α).1.Carrier (recD β).1.Carrier := by
    intro α β h
    exact transportId (hStage α) (hStage β)
  have transport_inj : ∀ (A B : InsertionStage) (eA : A = S) (eB : B = S),
      Function.Injective (transportId eA eB) := by
    intro A B eA eB
    cases eA
    cases eB
    exact fun x y hxy => hxy
  have hemb : ∀ {α β : InsertionChainIndex F} (h : α ≤ β),
      Function.Injective (emb h) := by
    intro α β h
    exact transport_inj _ _ (hStage α) (hStage β)
  have transport_id : ∀ (A : InsertionStage) (eA : A = S),
      transportId eA eA = BoundedLatticeHom.id A.Carrier := by
    intro A eA
    cases eA
    rfl
  have hemb_id : ∀ α, emb (le_refl α) = BoundedLatticeHom.id (recD α).1.Carrier := by
    intro α
    exact transport_id _ (hStage α)
  have transport_comp : ∀ (A B C : InsertionStage)
      (eA : A = S) (eB : B = S) (eC : C = S),
      transportId eA eC = (transportId eB eC).comp (transportId eA eB) := by
    intro A B C eA eB eC
    cases eA
    cases eB
    cases eC
    rfl
  have hemb_comp : ∀ {α β γ : InsertionChainIndex F}
      (hab : α ≤ β) (hbc : β ≤ γ),
      emb (hab.trans hbc) = (emb hbc).comp (emb hab) := by
    intro α β γ hab hbc
    exact transport_comp _ _ _ (hStage α) (hStage β) (hStage γ)
  have transport_dense : ∀ (A B : InsertionStage)
      (eA : A = S) (eB : B = S) (a : A.Carrier),
      a ∈ A.dense.carrier → transportId eA eB a ∈ B.dense.carrier := by
    intro A B eA eB a ha
    cases eA
    cases eB
    exact ha
  have hemb_dense : ∀ {α β : InsertionChainIndex F} (h : α ≤ β)
      (a : (recD α).1.Carrier), a ∈ (recD α).1.dense.carrier →
        emb h a ∈ (recD β).1.dense.carrier := by
    intro α β h a ha
    exact transport_dense _ _ (hStage α) (hStage β) a ha
  have transport_heq : ∀ (A B : InsertionStage) (eA : A = S) (eB : B = S),
      HEq (transportId eA eB) (BoundedLatticeHom.id S.Carrier) := by
    intro A B eA eB
    cases eA
    cases eB
    exact HEq.rfl
  have transport_step : ∀ (A B : InsertionStage) (γ : F.Index)
      (p : BooleanInsertionParameters A.Carrier (F.G γ))
      (hp : p.element = ⊥) (hpd : p.oldDense = A.dense)
      (eA : A = S) (eB : B = S) (eStep : B = (booleanInsertion p).toStage),
      InsertionChainStep A B γ (transportId eA eB) := by
    intro A B γ p hp hpd eA eB eStep
    refine ⟨p, eStep, ?_⟩
    cases eStep
    have hproj : HEq (booleanInsertion p).old (BoundedLatticeHom.id A.Carrier) := by
      unfold booleanInsertion
      rw [dif_pos hp]
    have hid : HEq (BoundedLatticeHom.id A.Carrier)
        (BoundedLatticeHom.id S.Carrier) := by
      cases eA
      exact HEq.rfl
    apply eq_of_heq
    exact (transport_heq A (booleanInsertion p).toStage eA eB).trans
      (hproj.trans hid).symm
  let K : InsertionChain F :=
    { initial := S
      stage := fun α => (recD α).1
      stage_zero := by
        exact hStage (↑(InsertionChainIndex.zero F))
      stage_ccc := fun α => (recD α).2.1
      stage_dense := fun α => (recD α).2.2.1
      embedding := fun {α β} h => emb h
      embedding_injective := fun {α β} h => hemb h
      embedding_id := fun α => hemb_id α
      embedding_comp := fun {α β γ} hab hbc => hemb_comp hab hbc
      embedding_dense := fun {α β} h a ha => hemb_dense h a ha
      successor := fun γ => by
        apply transport_step (recD (γ : InsertionChainIndex F)).1
          (recD (InsertionChainIndex.succ F γ)).1 γ
          (mkP (recD (γ : InsertionChainIndex F)) γ)
          (by rfl) (by rfl) (hStage _) (hStage _) (hsucc γ)
      limit_union := by
        intro δ hδ a ha
        obtain ⟨α, hα⟩ := not_isMin_iff.mp hδ.not_isMin
        refine ⟨α, hα, ?_, ?_, ?_⟩
        · exact transportId (hStage δ) (hStage α) a
        · exact transport_dense _ _ (hStage δ) (hStage α) a ha
        · have hc := transport_comp (recD δ).1 (recD α).1 (recD δ).1
              (hStage δ) (hStage α) (hStage δ)
          have hi := transport_id (recD δ).1 (hStage δ)
          have he := congrArg (fun f => f a) hc
          calc
            transportId (hStage α) (hStage δ)
                (transportId (hStage δ) (hStage α) a) =
                transportId (hStage δ) (hStage δ) a := he.symm
            _ = a := by
              simpa using congrArg (fun f : BoundedLatticeHom (recD δ).1.Carrier
                (recD δ).1.Carrier => f a) hi }
  have hKinitial : K.initial =
      ({ Carrier := C₀
         completeBooleanAlgebra := inferInstance
         dense := A₀ } : InsertionStage) := by
    rfl
  have hJoin : ∀ {α β : InsertionChainIndex F} (h : α ≤ β),
      BooleanAlgebra.IsJoinPreservingEmbedding (K.embedding h) := by
    have transport_join : ∀ (A B : InsertionStage) (eA : A = S) (eB : B = S)
        (U : Set A.Carrier),
        transportId eA eB (sSup U) = sSup (transportId eA eB '' U) := by
      intro A B eA eB U
      cases eA
      cases eB
      simp [transportId, Set.image_id]
    intro α β h
    refine ⟨hemb h, ?_⟩
    intro U
    exact transport_join _ _ (hStage α) (hStage β) U
  have hReg : ∀ {α β : InsertionChainIndex F} (h : α ≤ β),
      BooleanAlgebra.IsRegularEmbedding (K.denseEmbedding h) := by
    have transport_reg : ∀ (A B : InsertionStage) (eA : A = S) (eB : B = S)
        (f : BoundedLatticeHom A.dense B.dense)
        (hf : ∀ x : A.dense, (f x : B.Carrier) = transportId eA eB x),
        BooleanAlgebra.IsRegularEmbedding f := by
      intro A B eA eB f hf
      cases eA
      cases eB
      have hfid : f = BoundedLatticeHom.id S.dense := by
        ext x
        simpa [transportId] using hf x
      rw [hfid]
      refine ⟨fun x y hxy => hxy, ?_⟩
      intro M hM
      simpa using hM
    intro α β h
    exact transport_reg _ _ (hStage α) (hStage β) (K.denseEmbedding h) (fun x => rfl)
  exact ⟨K, hKinitial, ⟨hJoin, hReg⟩⟩


end Paper
