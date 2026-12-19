import Paper.BooleanAlgebra.InsertionChainRedenseStep
import Paper.BooleanAlgebra.InsertionChainIndexFacts

/-! # Dense recursion in the original complete-stage diagram

Source: Definition 7.6 and the construction following Lemma 7.10 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 46--49.
-/

namespace Paper.InsertionChain

universe u

/-- The dense algebras can be reconstructed on the original complete carriers.

Source: Definitions 7.1 and 7.6 and Proposition 7.3, pp. 43--49. Recurse over
the stage indices, keeping the zero dense algebra. At a successor apply
`InsertionChainStep.exists_redense`. At a limit take the Boolean closure of
the union of the preceding new dense images. This closure is dense: an original
dense element below any positive element comes from an earlier stage, where
the new density supplies a smaller positive element. Injectivity preserves
its positivity. Induction on the target stage then proves that all embeddings
carry the new dense algebras into one another. Consequently the limit union
is already closed under Boolean operations, since any two representatives
can be moved to their maximum index. Closure therefore adds no elements.
-/
theorem exists_sourceDense_algebras {F : TestFamily.{u}} (C : InsertionChain F) :
    ∃ A : ∀ α, BooleanSubalgebra (C.stage α).Carrier,
      A (InsertionChainIndex.zero F) = (C.stage (InsertionChainIndex.zero F)).dense ∧
      (∀ α, IsOrderDense (A α : Set (C.stage α).Carrier)) ∧
      (∀ {α β} (h : α ≤ β) (a : (C.stage α).Carrier), a ∈ A α →
        C.embedding h a ∈ A β) ∧
      (∀ γ : F.Index,
        ∃ s : InsertionChainStep
          { C.stage γ with dense := A γ }
          { C.stage (InsertionChainIndex.succ F γ) with
            dense := A (InsertionChainIndex.succ F γ) } γ
          (C.embedding (Order.le_succ (γ : InsertionChainIndex F))),
          s.parameters.oldDense = A γ ∧
          s.parameters.generators = F.GGenerators γ ∧
          s.parameters.element = (C.successor γ).parameters.element) ∧
      ∀ δ, Order.IsSuccLimit δ → ∀ a ∈ A δ,
        ∃ α, ∃ hα : α < δ, ∃ x, x ∈ A α ∧ C.embedding hα.le x = a := by
  classical
  let D (α : InsertionChainIndex F) :=
    {A : BooleanSubalgebra (C.stage α).Carrier // IsOrderDense (A : Set (C.stage α).Carrier)}
  let Next (γ : F.Index) (r : D γ) :=
    {B : D (InsertionChainIndex.succ F γ) //
      ∃ s : InsertionChainStep { C.stage γ with dense := r.val }
        { C.stage (InsertionChainIndex.succ F γ) with dense := B.val } γ
        (C.embedding (Order.le_succ (γ : InsertionChainIndex F))),
        (∀ a ∈ r.val, C.embedding (Order.le_succ (γ : InsertionChainIndex F)) a ∈ B.val) ∧
        s.parameters.oldDense = r.val ∧
        s.parameters.generators = F.GGenerators γ ∧
        s.parameters.element = (C.successor γ).parameters.element}
  have hnext (γ : F.Index) (r : D γ) : Nonempty (Next γ r) := by
    obtain ⟨B, s, hd, hm, hA, hX, hu⟩ := (C.successor γ).exists_redense r.val r.property
    exact ⟨⟨⟨B, hd⟩, s, hm, hA, hX, hu⟩⟩
  let next (γ : F.Index) (r : D γ) : Next γ r := Classical.choice (hnext γ r)
  let lim (δ : InsertionChainIndex F) (hδ : Order.IsSuccLimit δ)
      (r : ∀ α < δ, D α) : D δ := by
    let U : Set (C.stage δ).Carrier :=
      {a | ∃ α, ∃ hα : α < δ, ∃ x, x ∈ (r α hα).val ∧ C.embedding hα.le x = a}
    refine ⟨BooleanSubalgebra.closure U, ?_⟩
    intro x hx
    obtain ⟨a, ha, hapos, hax⟩ := C.stage_dense δ x hx
    obtain ⟨α, hα, b, hb, hba⟩ := C.limit_union δ hδ a ha
    have hbpos : ⊥ < b := by
      apply bot_lt_iff_ne_bot.mpr
      intro hz
      have ha0 : a = ⊥ := by simpa [hz] using hba.symm
      exact (ne_of_gt hapos) ha0
    obtain ⟨d, hd, hdpos, hdb⟩ := (r α hα).property b hbpos
    refine ⟨C.embedding hα.le d, BooleanSubalgebra.subset_closure
      ⟨α, hα, d, hd, rfl⟩, ?_, ?_⟩
    · apply bot_lt_iff_ne_bot.mpr
      intro hz
      exact (ne_of_gt hdpos) (C.embedding_injective hα.le (hz.trans (map_bot _).symm))
    · exact ((OrderHomClass.monotone (C.embedding hα.le) hdb).trans_eq hba).trans hax
  let recD : ∀ α, D α := fun α ↦
    SuccOrder.limitRecOn α
      (motive := D)
      (fun α _ ↦ ⟨(C.stage α).dense, C.stage_dense α⟩)
      (fun α hα r ↦ by
        induction α using WithTop.recTopCoe with
        | top => exact (hα isMax_top).elim
        | coe γ => exact (next γ r).val)
      lim
  have hzero : (recD (InsertionChainIndex.zero F)).val =
      (C.stage (InsertionChainIndex.zero F)).dense := by
    dsimp only [recD]
    rw [SuccOrder.limitRecOn_isMin _ _ _
      (show IsMin (InsertionChainIndex.zero F : InsertionChainIndex F) from
        fun α _ ↦ InsertionChainIndex.zero_le F α)]
  have hsucc (γ : F.Index) : recD (InsertionChainIndex.succ F γ) =
      (next γ (recD γ)).val := by
    dsimp only [recD, InsertionChainIndex.succ]
    rw [SuccOrder.limitRecOn_succ_of_not_isMax _ _ _
      (not_isMax_of_lt (WithTop.coe_lt_top γ))]
    rfl
  have hlim (δ : InsertionChainIndex F) (hδ : Order.IsSuccLimit δ) :
      recD δ = lim δ hδ (fun α _ ↦ recD α) := by
    dsimp only [recD]
    rw [SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hδ]
  have hstep (γ : F.Index) :
      ∃ s : InsertionChainStep { C.stage γ with dense := (recD γ).val }
        { C.stage (InsertionChainIndex.succ F γ) with
          dense := (recD (InsertionChainIndex.succ F γ)).val } γ
        (C.embedding (Order.le_succ (γ : InsertionChainIndex F))),
        (∀ a ∈ (recD γ).val,
          C.embedding (Order.le_succ (γ : InsertionChainIndex F)) a ∈
            (recD (InsertionChainIndex.succ F γ)).val) ∧
        s.parameters.oldDense = (recD γ).val ∧
        s.parameters.generators = F.GGenerators γ ∧
        s.parameters.element = (C.successor γ).parameters.element := by
    rw [hsucc]
    exact (next γ (recD γ)).property
  have hemb : ∀ β, ∀ α (h : α ≤ β) (a : (C.stage α).Carrier),
      a ∈ (recD α).val → C.embedding h a ∈ (recD β).val := by
    apply InsertionChainIndex.induction F
    · intro α h a ha
      have heq : α = ↑(InsertionChainIndex.zero F) :=
        le_antisymm h (InsertionChainIndex.zero_le F α)
      subst α
      simpa only [C.embedding_id, BoundedLatticeHom.id_apply] using ha
    · intro γ ih α h a ha
      by_cases hαγ : α ≤ (γ : InsertionChainIndex F)
      · have hm := (hstep γ).choose_spec.1 _ (ih α hαγ a ha)
        rwa [← BoundedLatticeHom.comp_apply, ← C.embedding_comp] at hm
      · have heq : α = InsertionChainIndex.succ F γ :=
          le_antisymm h (Order.succ_le_of_lt (lt_of_not_ge hαγ))
        subst α
        simpa only [C.embedding_id, BoundedLatticeHom.id_apply] using ha
    · intro δ hδ ih α h a ha
      by_cases heq : α = δ
      · subst α
        simpa only [C.embedding_id, BoundedLatticeHom.id_apply] using ha
      · have hα : α < δ := lt_of_le_of_ne h heq
        rw [hlim δ hδ]
        exact BooleanSubalgebra.subset_closure ⟨α, hα, a, ha, rfl⟩
  refine ⟨fun α ↦ (recD α).val, hzero, fun α ↦ (recD α).property,
    (fun {_ _} h a ha ↦ hemb _ _ h a ha), ?_, ?_⟩
  · intro γ
    obtain ⟨s, _, hA, hX, hu⟩ := hstep γ
    exact ⟨s, hA, hX, hu⟩
  · intro δ hδ a ha
    change a ∈ (recD δ).val at ha
    rw [hlim δ hδ] at ha
    change a ∈ BooleanSubalgebra.closure _ at ha
    induction ha using BooleanSubalgebra.closure_bot_sup_induction with
    | mem x hx => exact hx
    | bot =>
      obtain ⟨α, hα⟩ := not_isMin_iff.mp hδ.not_isMin
      exact ⟨α, hα, ⊥, BooleanSubalgebra.bot_mem, map_bot _⟩
    | sup x hx y hy hxx hyy =>
      obtain ⟨α, hα, b, hb, hbx⟩ := hxx
      obtain ⟨β, hβ, c, hc, hcy⟩ := hyy
      let η := max α β
      have hη : η < δ := max_lt hα hβ
      let b' := C.embedding (le_max_left α β) b
      let c' := C.embedding (le_max_right α β) c
      refine ⟨η, hη, b' ⊔ c', BooleanSubalgebra.sup_mem
        (hemb η α (le_max_left _ _) b hb) (hemb η β (le_max_right _ _) c hc), ?_⟩
      rw [map_sup]
      have hbx' : C.embedding hη.le b' = x := by
        rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
        exact hbx
      have hcy' : C.embedding hη.le c' = y := by
        rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
        exact hcy
      rw [hbx', hcy']
    | compl x hx ih =>
      obtain ⟨α, hα, b, hb, hbx⟩ := ih
      refine ⟨α, hα, bᶜ, BooleanSubalgebra.compl_mem hb, ?_⟩
      rw [map_compl', hbx]

end Paper.InsertionChain
