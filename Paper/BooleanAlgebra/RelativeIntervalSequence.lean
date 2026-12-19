import Paper.BooleanAlgebra.RelativeIntervalStages
import Paper.BooleanAlgebra.IdleInsertionStep
import Paper.BooleanAlgebra.InsertionStepDense
import Paper.BooleanAlgebra.InsertionChainIndexFacts

/-! # The transfinite sequence of reconstructed relative stages

Source: Proposition 7.21, pp. 56--57 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.RelativeStageData

universe u

variable {F : TestFamily.{u}} (C : InsertionChain F) (hC : C.IsSourceCompatible)
  {η ζ : InsertionChainIndex F} (hηζ : η ≤ ζ) (c : (C.stage η).Carrier)
  (S : InsertionStage.{u}) (E : S.Carrier ≃o BooleanInterval (C.embedding hηζ c))
  (hS : IsDenseSubalgebra S.dense)

/-- The minimal stage is the seed stage.
Source: the padding in Proposition 7.21, pp. 56--57. -/
noncomputable def atMin (α : InsertionChainIndex F) (hα : IsMin α) :
    RelativeStageData C hηζ c α :=
  seed S E hS α ((hα (InsertionChainIndex.zero_le F α)).trans
    (InsertionChainIndex.zero_le F ζ))

/-- The recursive successor choice. Before the seed it is the seed itself; afterwards use the
literal relative insertion successor.
Source: the successor construction in Proposition 7.21, pp. 56--57. -/
noncomputable def atSucc : (α : InsertionChainIndex F) → (¬ IsMax α) →
    RelativeStageData C hηζ c α → RelativeStageData C hηζ c (Order.succ α)
  | ⊤, hα, _ => (hα isMax_top).elim
  | (γ : F.Index), _, A =>
    if h : Order.succ (γ : InsertionChainIndex F) ≤ ζ then
      seed S E hS (Order.succ (γ : InsertionChainIndex F)) h
    else
      (exists_successor hC γ
        (le_of_not_gt (fun hγ ↦ h (Order.succ_le_of_lt hγ))) A).choose

/-- The recursive limit choice uses the seed before the restart and the dense closure afterwards.
Source: the limit construction in Proposition 7.21, pp. 56--57. -/
noncomputable def atLimit (δ : InsertionChainIndex F) (hδ : Order.IsSuccLimit δ)
    (A : ∀ β, β < δ → RelativeStageData C hηζ c β) : RelativeStageData C hηζ c δ := by
  classical
  exact if h : δ ≤ ζ then seed S E hS δ h else limit (lt_of_not_ge h) hδ A

/-- The well-founded sequence of complete dense relative stages.
Source: Proposition 7.21, pp. 56--57. The recursion carries actual data, never postponed data. -/
noncomputable def sequence (α : InsertionChainIndex F) : RelativeStageData C hηζ c α :=
  SuccOrder.limitRecOn α (atMin C hηζ c S E hS)
    (atSucc C hC hηζ c S E hS) (atLimit C hηζ c S E hS)

/-- The successor equation of the recursive sequence.
Source: Proposition 7.21, pp. 56--57. Proof: the successor equation of well-founded recursion. -/
theorem sequence_succ (γ : F.Index) :
    sequence C hC hηζ c S E hS (Order.succ (γ : InsertionChainIndex F)) =
      atSucc C hC hηζ c S E hS γ (WithTop.coe_lt_top γ).not_isMax
        (sequence C hC hηζ c S E hS γ) :=
  SuccOrder.limitRecOn_succ_of_not_isMax _ _ _ (WithTop.coe_lt_top γ).not_isMax

/-- The limit equation of the recursive sequence.
Source: Proposition 7.21, pp. 56--57. Proof: the limit equation of well-founded recursion. -/
theorem sequence_limit (δ : InsertionChainIndex F) (hδ : Order.IsSuccLimit δ) :
    sequence C hC hηζ c S E hS δ = atLimit C hηζ c S E hS δ hδ
      (fun β _ ↦ sequence C hC hηζ c S E hS β) :=
  SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hδ

/-- Before and at the restart, the recursive state is exactly the seed comparison state.
Source: the padding in Proposition 7.21, pp. 56--57.
Proof: inspect the minimal, successor and limit equations. Every branch before the seed returns
the seed state directly, independently of its recursive arguments. -/
theorem sequence_seed (α : InsertionChainIndex F) (hα : α ≤ ζ) :
    sequence C hC hηζ c S E hS α = seed S E hS α hα := by
  induction α using SuccOrder.limitRecOn with
  | isMin α hmin =>
    unfold sequence
    rw [SuccOrder.limitRecOn_isMin _ _ _ hmin]
    rfl
  | succ α hnot ih =>
    cases α using WithTop.recTopCoe with
    | top => exact (hnot isMax_top).elim
    | coe γ =>
      change sequence C hC hηζ c S E hS (Order.succ (γ : InsertionChainIndex F)) = _
      rw [sequence_succ]
      simp only [atSucc, dite_eq_left hα]
  | isSuccLimit δ hδ ih =>
    rw [sequence_limit C hC hηζ c S E hS δ hδ]
    simp only [atLimit, dite_eq_left hα]

/-- Each adjacent pair in the recursive sequence is a source-compatible literal insertion step.
Source: Proposition 7.21, pp. 56--57.
Proof: below the seed use the idle step and the seed-state equations. Otherwise the recursive
choice comes with precisely this step certificate from the rebased insertion theorem. -/
theorem sequence_successor (γ : F.Index) :
    ∃ step : InsertionChainStep
      (sequence C hC hηζ c S E hS γ).stage
      (sequence C hC hηζ c S E hS (Order.succ (γ : InsertionChainIndex F))).stage γ
      ((sequence C hC hηζ c S E hS γ).map
        (sequence C hC hηζ c S E hS (Order.succ (γ : InsertionChainIndex F))) (Order.le_succ _)),
      step.parameters.oldDense = (sequence C hC hηζ c S E hS γ).stage.dense ∧
        step.parameters.generators = F.GGenerators γ := by
  classical
  rw [sequence_succ]
  by_cases h : Order.succ (γ : InsertionChainIndex F) ≤ ζ
  · have hγ : (γ : InsertionChainIndex F) ≤ ζ := (Order.le_succ _).trans h
    have hn : atSucc C hC hηζ c S E hS γ (WithTop.coe_lt_top γ).not_isMax
        (sequence C hC hηζ c S E hS γ) =
        seed S E hS (Order.succ (γ : InsertionChainIndex F)) h := by
      simp only [atSucc, dite_eq_left h]
    rw [hn, sequence_seed C hC hηζ c S E hS γ hγ, seed_map]
    exact exists_idle_step hC S (seed S E hS γ hγ).ccc hS γ
  · have hn : atSucc C hC hηζ c S E hS γ (WithTop.coe_lt_top γ).not_isMax
        (sequence C hC hηζ c S E hS γ) =
        (exists_successor hC γ
          (le_of_not_gt (fun hγ ↦ h (Order.succ_le_of_lt hγ)))
          (sequence C hC hηζ c S E hS γ)).choose := by
      simp only [atSucc, dite_eq_right h]
    rw [hn]
    exact (exists_successor hC γ
      (le_of_not_gt (fun hγ ↦ h (Order.succ_le_of_lt hγ)))
      (sequence C hC hηζ c S E hS γ)).choose_spec

local notation "D" => sequence C hC hηζ c S E hS

/-- Every direct map carries the earlier designated dense algebra into the later one.
Source: Proposition 7.21, pp. 56--57.
Proof: induct on the target. At a successor compose the preceding dense inclusion with the
old dense inclusion of the insertion. At a later limit the image is a closure generator.
Before the seed all states and maps are the seed and its identity. -/
theorem sequence_map_dense {α β : InsertionChainIndex F} (h : α ≤ β)
    (a : (D α).stage.Carrier) (ha : a ∈ (D α).stage.dense) :
    (D α).map (D β) h a ∈ (D β).stage.dense := by
  induction β using SuccOrder.limitRecOn generalizing α with
  | isMin β hmin =>
    have heq : α = β := le_antisymm h (hmin h)
    subst α
    simpa only [map_id, BoundedLatticeHom.id_apply] using ha
  | succ β hnot ih =>
    by_cases heq : α = Order.succ β
    · subst α
      simpa only [map_id, BoundedLatticeHom.id_apply] using ha
    have hαβ : α ≤ β := (Order.lt_succ_iff_of_not_isMax hnot).mp
      ((lt_or_eq_of_le h).resolve_right heq)
    cases β using WithTop.recTopCoe with
    | top => exact (hnot isMax_top).elim
    | coe γ =>
      obtain ⟨step, hstep, _⟩ := sequence_successor C hC hηζ c S E hS γ
      have hm := step.map_dense hstep _ (ih hαβ a ha)
      rw [← BoundedLatticeHom.comp_apply, ← map_comp] at hm
      exact hm
  | isSuccLimit δ hδ ih =>
    by_cases heq : α = δ
    · subst α
      simpa only [map_id, BoundedLatticeHom.id_apply] using ha
    have hαδ : α < δ := (lt_or_eq_of_le h).resolve_right heq
    by_cases hδζ : δ ≤ ζ
    · have hαζ : α ≤ ζ := h.trans hδζ
      revert a
      rw [sequence_seed C hC hηζ c S E hS α hαζ,
        sequence_seed C hC hηζ c S E hS δ hδζ, seed_map]
      exact fun a ha ↦ ha
    · have hL : D δ = limit (lt_of_not_ge hδζ) hδ (fun β _ ↦ D β) := by
        rw [sequence_limit C hC hηζ c S E hS δ hδ]
        simp only [atLimit, dite_eq_right hδζ]
      rw [hL]
      exact limit_map_mem (lt_of_not_ge hδζ) hδ (fun β _ ↦ D β) α hαδ a ha

/-- At every nonzero limit the designated algebra is exactly the union of earlier dense images.
Source: Proposition 7.21, pp. 56--57.
Proof: before the seed choose any proper earlier index and the same seed element. Afterwards
apply the generated-limit union theorem, using the already proved direct dense inclusions. -/
theorem sequence_limit_union (δ : InsertionChainIndex F) (hδ : Order.IsSuccLimit δ)
    (a : (D δ).stage.Carrier) (ha : a ∈ (D δ).stage.dense) :
    ∃ (α : InsertionChainIndex F) (hα : α < δ) (x : (D α).stage.Carrier),
      x ∈ (D α).stage.dense ∧ (D α).map (D δ) hα.le x = a := by
  by_cases hδζ : δ ≤ ζ
  · obtain ⟨α, hα⟩ := hδ.nonempty_Iio
    have hαζ : α ≤ ζ := hα.le.trans hδζ
    refine ⟨α, hα, ?_⟩
    revert a
    rw [sequence_seed C hC hηζ c S E hS α hαζ,
      sequence_seed C hC hηζ c S E hS δ hδζ, seed_map]
    exact fun a ha ↦ ⟨a, ha, rfl⟩
  · have hL : D δ = limit (lt_of_not_ge hδζ) hδ (fun β _ ↦ D β) := by
      rw [sequence_limit C hC hηζ c S E hS δ hδ]
      simp only [atLimit, dite_eq_right hδζ]
    revert a
    rw [hL]
    exact fun a ha ↦ limit_union (lt_of_not_ge hδζ) hδ (fun β _ ↦ D β)
      (fun α β _ _ hab x hx ↦ sequence_map_dense C hC hηζ c S E hS hab x hx) a ha

end Paper.RelativeStageData
