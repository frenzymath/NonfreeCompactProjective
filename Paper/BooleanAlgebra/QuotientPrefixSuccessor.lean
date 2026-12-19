import Paper.BooleanAlgebra.QuotientInsertionPrefix
import Paper.BooleanAlgebra.QuotientInsertionSuccessor

/-!
# Extending a quotient insertion prefix by one successor

Source: Definition 7.6 and Theorem 8.2, printed pp. 46--49 and 61--62 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

/-- A quotient prefix extends through the next insertion, retaining all its earlier data.

Source: the successor paragraphs of Definition 7.6 and Theorem 8.2, pp. 48 and 61--62.

Proof: let `H` be `P.history γ le_rfl` and `b = point γ H`. Its quotient image is bottom
by `hpoint`. Apply `exists_quotientInsertionSuccessor` to the endpoint of `P`, its stored
density, ccc and size, its quotient, `iota γ`, and `b`. Denote the resulting parameters
by `p`, the successor stage by `T`, the old complete map by `e`, and the new quotient by `r`.
On the closed successor interval, retain each stage at most `γ` and put `T` at `succ γ`.
Every index strictly below `succ γ` is at most `γ`. Retain all earlier maps; use `e` composed
with the old endpoint map for maps into the new stage, and the identity at the new stage.
Injectivity and preservation of arbitrary joins compose; dense membership follows from the
regular dense old inclusion in the successor package. Identity, composition and quotient
compatibility follow from those of `P` and `r.comp e = P.quotient endpoint`.

Retain the old insertion steps literally. At `γ` use `p`, with stage equality reflexive
and adjacent map equal to `e` by the old endpoint identity. A nonzero limit at most the
new endpoint is strictly below it, since the new endpoint covers `γ`; retain its old dense
union witnesses. The old seed and factor lifts persist, and the new factor lift is the one
in the successor package. The parameter equation is precisely `p.element = bᶜ`.
Restriction to `γ` recovers the old stage, map, quotient and insertion-step data, so it is
equal to `P` by structure extensionality and proof irrelevance. In particular all old local
histories are unchanged, as certified by `restrict_history`, so every old local-rule
equation persists. This also covers `b = 0`; it is an insertion below one. -/
theorem exists_successorQuotientInsertionPrefix (F : TestFamily.{u})
    {Q : Type v} [CompleteBooleanAlgebra Q] [Nontrivial Q]
    (S : InsertionStage.{u}) (q0 : BoundedLatticeHom S.Carrier Q)
    (iota : ∀ γ : F.Index, BoundedLatticeHom (F.G γ) Q)
    (point : ∀ γ : F.Index, (H : QuotientInsertionHistory F Q γ) →
      (H.stage ⟨(γ : InsertionChainIndex F), le_refl (γ : InsertionChainIndex F)⟩).Carrier)
    (hpoint : ∀ (γ : F.Index) (H : QuotientInsertionHistory F Q γ),
      H.quotient (point γ H) = ⊥)
    (γ : F.Index) (P : QuotientInsertionPrefix F Q γ)
    (hP : P.Follows S q0 iota point) :
    ∃ P' : QuotientInsertionPrefix F Q (InsertionChainIndex.succ F γ),
      P'.Follows S q0 iota point ∧ P'.restrict (Order.le_succ _) = P := by
  classical
  let c : Set.Iic (γ : InsertionChainIndex F) := ⟨γ, le_refl (γ : InsertionChainIndex F)⟩
  obtain ⟨p, r, g, _, _, hpb, hre, hrg, hccc, hdense, he, hsize, j, hj, _⟩ :=
    exists_quotientInsertionSuccessor F γ (P.stage c) (P.stage_dense c) (P.stage_ccc c)
      (P.size c) (P.quotient c) (iota γ) (point γ (P.history γ le_rfl))
      (hpoint γ (P.history γ le_rfl))
  let T := (booleanInsertion p).toStage
  let e := (booleanInsertion p).old
  have hedense (a : (P.stage c).Carrier) (ha : a ∈ (P.stage c).dense) :
      e a ∈ T.dense := by
    have h := DFunLike.congr_fun hj (⟨a, ha⟩ : (P.stage c).dense)
    exact h ▸ (j ⟨a, ha⟩).property
  have hnot : ¬ IsMax (γ : InsertionChainIndex F) := (WithTop.coe_lt_top γ).not_isMax
  have hlt : (γ : InsertionChainIndex F) < InsertionChainIndex.succ F γ :=
    Order.lt_succ_of_not_isMax hnot
  -- Adjoin one formal top to the old interval, so the diagram maps reduce by cases.
  let f : Set.Iic (InsertionChainIndex.succ F γ) →
      WithTop (Set.Iic (γ : InsertionChainIndex F)) :=
    fun α ↦ if h : α.val ∈ Set.Iic (γ : InsertionChainIndex F) then some ⟨α.val, h⟩ else none
  have fm : ∀ {α β : Set.Iic (InsertionChainIndex.succ F γ)},
      α ≤ β → f α ≤ f β := by
    intro α β h
    dsimp only [f]
    by_cases hα : α.val ≤ (γ : InsertionChainIndex F)
    · by_cases hβ : β.val ≤ (γ : InsertionChainIndex F)
      · erw [dite_eq_left hα, dite_eq_left hβ]
        exact WithTop.coe_le_coe.mpr
          (show (⟨α.val, hα⟩ : Set.Iic (γ : InsertionChainIndex F)) ≤ ⟨β.val, hβ⟩ from h)
      · erw [dite_eq_left hα, dite_eq_right hβ]
        exact le_top
    · have hβ : ¬ β.val ≤ (γ : InsertionChainIndex F) :=
        fun hβ ↦ hα (le_trans (show α.val ≤ β.val from h) hβ)
      erw [dite_eq_right hα, dite_eq_right hβ]
      exact le_rfl
  let st : WithTop (Set.Iic (γ : InsertionChainIndex F)) → InsertionStage.{u}
    | none => T
    | some α => P.stage α
  let em : ∀ {α β : WithTop (Set.Iic (γ : InsertionChainIndex F))}, α ≤ β →
      BoundedLatticeHom (st α).Carrier (st β).Carrier
    | none, none, _ => BoundedLatticeHom.id T.Carrier
    | some α, none, _ => e.comp (P.embedding (β := c) (show α ≤ c from α.property))
    | none, some β, h => False.elim (WithTop.not_top_le_coe β h)
    | some α, some β, h => P.embedding (WithTop.coe_le_coe.mp h)
  let qt : ∀ α : WithTop (Set.Iic (γ : InsertionChainIndex F)),
      BoundedLatticeHom (st α).Carrier Q
    | none => r
    | some α => P.quotient α
  have em_complete : ∀ {α β} (h : α ≤ β),
      BooleanAlgebra.IsJoinPreservingEmbedding (em h) := by
    intro α β h
    cases α with
    | top =>
      have hb : β = ⊤ := top_le_iff.mp h
      subst β
      exact ⟨Function.injective_id, by intro U; change sSup U = sSup (id '' U); rw [Set.image_id]⟩
    | coe α =>
      cases β with
      | top =>
        refine ⟨he.1.comp (P.embedding_complete (β := c) α.property).1, ?_⟩
        intro U
        change e (P.embedding α.property (sSup U)) = _
        rw [(P.embedding_complete α.property).2, he.2, Set.image_image]
        rfl
      | coe β => exact P.embedding_complete (WithTop.coe_le_coe.mp h)
  have em_id : ∀ α, em (le_refl α) = BoundedLatticeHom.id (st α).Carrier := by
    intro α
    cases α with
    | top => rfl
    | coe α => exact P.embedding_id α
  have em_comp : ∀ {α β ζ} (hab : α ≤ β) (hbc : β ≤ ζ),
      em (hab.trans hbc) = (em hbc).comp (em hab) := by
    intro α β ζ hab hbc
    cases ζ with
    | coe ζ =>
      obtain ⟨β, rfl⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hbc)
      obtain ⟨α, rfl⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hab)
      exact P.embedding_comp (WithTop.coe_le_coe.mp hab) (WithTop.coe_le_coe.mp hbc)
    | top =>
      cases β with
      | top => exact (BoundedLatticeHom.id_comp (em hab)).symm
      | coe β =>
        obtain ⟨α, rfl⟩ := WithTop.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top hab)
        change e.comp (P.embedding _) =
          (e.comp (P.embedding _)).comp (P.embedding _)
        erw [BoundedLatticeHom.comp_assoc, ← P.embedding_comp]
  have em_dense : ∀ {α β} (h : α ≤ β) (a : (st α).Carrier),
      a ∈ (st α).dense → em h a ∈ (st β).dense := by
    intro α β h
    cases α with
    | top =>
      have hb : β = ⊤ := top_le_iff.mp h
      subst β
      exact fun _ ha ↦ ha
    | coe α =>
      cases β with
      | top => exact fun a ha ↦ hedense _ (P.embedding_dense α.property a ha)
      | coe β => exact P.embedding_dense (WithTop.coe_le_coe.mp h)
  have qt_comp : ∀ {α β} (h : α ≤ β), (qt β).comp (em h) = qt α := by
    intro α β h
    cases α with
    | top =>
      have hb : β = ⊤ := top_le_iff.mp h
      subst β
      exact BoundedLatticeHom.comp_id _
    | coe α =>
      cases β with
      | top =>
        change r.comp (e.comp (P.embedding _)) = P.quotient α
        rw [← BoundedLatticeHom.comp_assoc, hre]
        exact P.quotient_comp α.property
      | coe β => exact P.quotient_comp (WithTop.coe_le_coe.mp h)
  have fo (α : Set.Iic (InsertionChainIndex.succ F γ))
      (hα : α.val ≤ (γ : InsertionChainIndex F)) : f α = some ⟨α.val, hα⟩ :=
    dite_eq_left hα
  have fn (α : Set.Iic (InsertionChainIndex.succ F γ))
      (hα : ¬ α.val ≤ (γ : InsertionChainIndex F)) : f α = none := dite_eq_right hα
  have hindex (η : F.Index) (hη : InsertionChainIndex.succ F η ≤
      InsertionChainIndex.succ F γ) : (η : InsertionChainIndex F) ≤ γ := by
    exact (Order.lt_succ_iff_of_not_isMax hnot).mp
      ((Order.lt_succ_of_not_isMax (WithTop.coe_lt_top η).not_isMax).trans_le hη)
  have hold (η : F.Index) (hη : InsertionChainIndex.succ F η ≤
      InsertionChainIndex.succ F γ) (hne : η ≠ γ) :
      InsertionChainIndex.succ F η ≤ (γ : InsertionChainIndex F) := by
    apply (Order.succ_le_iff_of_not_isMax (WithTop.coe_lt_top η).not_isMax).mpr
    exact lt_of_le_of_ne (hindex η hη) (fun h ↦ hne (WithTop.coe_injective h))
  let oldStep (η : F.Index) (hη : InsertionChainIndex.succ F η ≤
      (γ : InsertionChainIndex F)) {a b : WithTop (Set.Iic (γ : InsertionChainIndex F))}
      (ha : a = some ⟨η, (Order.le_succ (η : InsertionChainIndex F)).trans hη⟩)
      (hb : b = some ⟨InsertionChainIndex.succ F η, hη⟩) (h : a ≤ b) :
      InsertionChainStep (st a) (st b) η (em h) := by
    subst a b
    exact P.successor η hη
  have oldStep_heq (η : F.Index) (hη : InsertionChainIndex.succ F η ≤
      (γ : InsertionChainIndex F)) {a b : WithTop (Set.Iic (γ : InsertionChainIndex F))}
      (ha : a = some ⟨η, (Order.le_succ (η : InsertionChainIndex F)).trans hη⟩)
      (hb : b = some ⟨InsertionChainIndex.succ F η, hη⟩) (h : a ≤ b) :
      HEq (oldStep η hη ha hb h) (P.successor η hη) := by
    subst a b
    rfl
  let newStep {a b : WithTop (Set.Iic (γ : InsertionChainIndex F))}
      (ha : a = some c) (hb : b = none) (h : a ≤ b) :
      InsertionChainStep (st a) (st b) γ (em h) := by
    subst a b
    refine ⟨p, rfl, ?_⟩
    change e.comp (P.embedding (le_refl c)) = e
    rw [P.embedding_id, BoundedLatticeHom.comp_id]
  have newStep_params {a b : WithTop (Set.Iic (γ : InsertionChainIndex F))}
      (ha : a = some c) (hb : b = none) (h : a ≤ b) :
      HEq (newStep ha hb h).parameters p := by
    subst a b
    rfl
  let hs : ∀ (η : F.Index) (hη : InsertionChainIndex.succ F η ≤
      InsertionChainIndex.succ F γ),
      InsertionChainStep
        (st (f ⟨η, (Order.le_succ (η : InsertionChainIndex F)).trans hη⟩))
        (st (f ⟨InsertionChainIndex.succ F η, hη⟩)) η
        (em (fm (Order.le_succ (η : InsertionChainIndex F)))) := by
    intro η hη
    let a : Set.Iic (InsertionChainIndex.succ F γ) :=
      ⟨η, (Order.le_succ (η : InsertionChainIndex F)).trans hη⟩
    let b : Set.Iic (InsertionChainIndex.succ F γ) := ⟨InsertionChainIndex.succ F η, hη⟩
    have hh : a ≤ b := Order.le_succ (η : InsertionChainIndex F)
    by_cases heq : η = γ
    · subst η
      exact newStep (fo a le_rfl) (fn b (not_le_of_gt hlt)) (fm hh)
    · have ho := hold η hη heq
      exact oldStep η ho (fo a ((Order.le_succ (η : InsertionChainIndex F)).trans ho))
        (fo b ho) (fm hh)
  let liftOld : Set.Iic (γ : InsertionChainIndex F) →
      Set.Iic (InsertionChainIndex.succ F γ) :=
    fun α ↦ ⟨α.val, α.property.trans (Order.le_succ (γ : InsertionChainIndex F))⟩
  have fOld : (fun α ↦ f (liftOld α)) = (fun α ↦ (some α : WithTop _)) := by
    funext α
    exact fo (liftOld α) α.property
  -- Identify the entire restricted index function before transporting dependent fields.
  have oldLimit (k : Set.Iic (γ : InsertionChainIndex F) →
      WithTop (Set.Iic (γ : InsertionChainIndex F)))
      (m : ∀ {α β}, α ≤ β → k α ≤ k β) (hk : k = fun α ↦ some α)
      (β : Set.Iic (γ : InsertionChainIndex F)) (hβ : Order.IsSuccLimit β.val) :
      ∀ a : (st (k β)).Carrier, a ∈ (st (k β)).dense →
        ∃ (α : Set.Iic (γ : InsertionChainIndex F)) (hα : α < β)
          (x : (st (k α)).Carrier), x ∈ (st (k α)).dense ∧ em (m hα.le) x = a := by
    subst k
    exact P.limit_union β hβ
  let R : QuotientInsertionPrefix F Q (InsertionChainIndex.succ F γ) :=
    { stage := fun α ↦ st (f α)
      stage_ccc := fun α ↦ by
        cases hf : f α with
        | top => exact hccc
        | coe β => exact P.stage_ccc β
      stage_dense := fun α ↦ by
        cases hf : f α with
        | top => exact hdense
        | coe β => exact P.stage_dense β
      size := fun α ↦ by
        cases hf : f α with
        | top => exact hsize
        | coe β => exact P.size β
      embedding := fun h ↦ em (fm h)
      embedding_complete := fun h ↦ em_complete (fm h)
      embedding_id := fun α ↦ em_id (f α)
      embedding_comp := fun hab hbc ↦ em_comp (fm hab) (fm hbc)
      embedding_dense := fun h ↦ em_dense (fm h)
      quotient := fun α ↦ qt (f α)
      quotient_comp := fun h ↦ qt_comp (fm h)
      successor := hs
      limit_union := by
        intro β hβ
        have hb : β.val ≤ (γ : InsertionChainIndex F) := hβ.le_succ_iff.mp β.property
        intro a ha
        obtain ⟨α, hα, x, hx, heq⟩ := oldLimit (fun α ↦ f (liftOld α))
          (fun h ↦ fm h) fOld ⟨β.val, hb⟩ hβ a ha
        exact ⟨liftOld α, hα, x, hx, heq⟩ }
  have oldMap (k : Set.Iic (γ : InsertionChainIndex F) →
      WithTop (Set.Iic (γ : InsertionChainIndex F)))
      (m : ∀ {α β}, α ≤ β → k α ≤ k β) (hk : k = fun α ↦ some α) :
      HEq (fun {α β} (h : α ≤ β) ↦ @em (k α) (k β) (m h)) (@P.embedding) := by
    subst k
    rfl
  have oldQuot (k : Set.Iic (γ : InsertionChainIndex F) →
      WithTop (Set.Iic (γ : InsertionChainIndex F))) (hk : k = fun α ↦ some α) :
      HEq (fun α ↦ qt (k α)) P.quotient := by
    subst k
    rfl
  have hsOld (η : F.Index) (hη : InsertionChainIndex.succ F η ≤
      (γ : InsertionChainIndex F)) :
      HEq (hs η (hη.trans (Order.le_succ _))) (P.successor η hη) := by
    have hne : η ≠ γ := by
      intro heq
      subst η
      exact hlt.not_ge hη
    dsimp only [hs]
    simp only [dite_eq_right hne]
    let a : Set.Iic (InsertionChainIndex.succ F γ) :=
      ⟨η, (Order.le_succ (η : InsertionChainIndex F)).trans
        (hη.trans (Order.le_succ (γ : InsertionChainIndex F)))⟩
    let b : Set.Iic (InsertionChainIndex.succ F γ) :=
      ⟨InsertionChainIndex.succ F η, hη.trans (Order.le_succ _)⟩
    have hh : a ≤ b := Order.le_succ (η : InsertionChainIndex F)
    exact oldStep_heq η hη (fo a ((Order.le_succ (η : InsertionChainIndex F)).trans hη))
      (fo b hη) (fm hh)
  -- The data fields agree; heterogeneous proof fields are irrelevant.
  have hrestrict : R.restrict (Order.le_succ _) = P := by
    dsimp only [QuotientInsertionPrefix.restrict, R]
    congr 1
    all_goals try exact proof_irrel_heq _ _
    · change (fun α ↦ st ((fun β ↦ f (liftOld β)) α)) = P.stage
      rw [fOld]
    · exact oldMap _ (fun h ↦ fm h) fOld
    · exact oldQuot _ fOld
    · apply Function.hfunext rfl
      intro η η' hη
      cases hη
      apply Function.hfunext rfl
      intro h h' hh
      exact hsOld η h
  have hOldFollow : (R.restrict (Order.le_succ _)).Follows S q0 iota point := by
    rw [hrestrict]
    exact hP
  have newFactor (b : WithTop (Set.Iic (γ : InsertionChainIndex F))) (hb : b = none) :
      ∃ g' : BoundedLatticeHom (F.G γ) (st b).Carrier, (qt b).comp g' = iota γ := by
    subst b
    exact ⟨g, hrg⟩
  have hHistory : R.history γ (Order.le_succ (γ : InsertionChainIndex F)) =
      P.history γ le_rfl := by
    change (R.restrict (Order.le_succ _)).history γ le_rfl = P.history γ le_rfl
    rw [hrestrict]
  have newRule (H : QuotientInsertionHistory F Q γ)
      (pH : BooleanInsertionParameters
        (H.stage ⟨γ, le_refl (γ : InsertionChainIndex F)⟩).Carrier (F.G γ))
      (hH : H = P.history γ le_rfl) (hpH : HEq pH p) :
      pH.element = (point γ H)ᶜ := by
    subst H
    rw [eq_of_heq hpH]
    exact hpb
  refine ⟨R, ⟨hOldFollow.1, hOldFollow.2.1, ?_, ?_⟩, hrestrict⟩
  · intro η hη
    by_cases heq : η = γ
    · subst η
      exact newFactor (f ⟨InsertionChainIndex.succ F γ, hη⟩)
        (fn _ (not_le_of_gt hlt))
    · exact hOldFollow.2.2.1 η (hold η hη heq)
  · intro η hη
    by_cases heq : η = γ
    · subst η
      apply newRule (R.history γ (Order.le_succ (γ : InsertionChainIndex F)))
        (R.successor γ hη).parameters hHistory
      change HEq (hs γ hη).parameters p
      dsimp only [hs]
      erw [dite_eq_left (rfl : γ = γ)]
      let a : Set.Iic (InsertionChainIndex.succ F γ) :=
        ⟨γ, (Order.le_succ (γ : InsertionChainIndex F)).trans hη⟩
      let b : Set.Iic (InsertionChainIndex.succ F γ) := ⟨InsertionChainIndex.succ F γ, hη⟩
      have hh : a ≤ b := Order.le_succ (γ : InsertionChainIndex F)
      exact newStep_params (fo a le_rfl) (fn b (not_le_of_gt hlt)) (fm hh)
    · exact hOldFollow.2.2.2 η (hold η hη heq)

end Paper
