import Paper.BooleanAlgebra.RelativeIntervalDiagram
import Paper.BooleanAlgebra.RebasedChainStep
import Paper.Codes.TreeStageParameters
import Paper.BooleanAlgebra.InsertionProperties

/-! # Recursive states for the relative interval construction

Source: Proposition 7.21, pp. 56--57 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A complete dense stage together with its comparison to the actual clipped interval.
Source: the relative-chain construction in Proposition 7.21, pp. 56--57. -/
structure RelativeStageData {F : TestFamily.{u}} (C : InsertionChain F)
    {η ζ : InsertionChainIndex F} (hηζ : η ≤ ζ) (c : (C.stage η).Carrier)
    (α : InsertionChainIndex F) where
  stage : InsertionStage.{u}
  iso : stage.Carrier ≃o C.relativeCarrier hηζ c α
  dense : IsDenseSubalgebra stage.dense

namespace RelativeStageData

variable {F : TestFamily.{u}} {C : InsertionChain F}
  {η ζ : InsertionChainIndex F} {hηζ : η ≤ ζ} {c : (C.stage η).Carrier}

/-- The maps on reconstructed stages are conjugates of the actual relative maps.
Source: the relative-chain construction in Proposition 7.21, pp. 56--57. -/
noncomputable def map {α β : InsertionChainIndex F}
    (A : RelativeStageData C hηζ c α) (B : RelativeStageData C hηζ c β) (h : α ≤ β) :
    BoundedLatticeHom A.stage.Carrier B.stage.Carrier :=
  (B.iso.symm : BoundedLatticeHom _ _).comp
    ((C.relativeMap hηζ c h).comp (A.iso : BoundedLatticeHom _ _))

/-- The comparison square commutes by the definition of conjugation.
Source: Proposition 7.21, pp. 56--57. Proof: cancel the target isomorphism and its inverse. -/
@[simp] theorem iso_map {α β : InsertionChainIndex F}
    (A : RelativeStageData C hηζ c α) (B : RelativeStageData C hηζ c β)
    (h : α ≤ β) (a : A.stage.Carrier) :
    B.iso (A.map B h a) = C.relativeMap hηζ c h (A.iso a) :=
  B.iso.apply_symm_apply _

/-- Conjugated maps are injective.
Source: Proposition 7.21, pp. 56--57. Proof: compose the three injective functions. -/
theorem map_injective {α β : InsertionChainIndex F}
    (A : RelativeStageData C hηζ c α) (B : RelativeStageData C hηζ c β) (h : α ≤ β) :
    Function.Injective (A.map B h) :=
  B.iso.symm.injective.comp ((C.relativeMap_injective hηζ c h).comp A.iso.injective)

/-- Conjugated identity maps are identities.
Source: Proposition 7.21, pp. 56--57. Proof: cancel both isomorphisms. -/
@[simp] theorem map_id {α : InsertionChainIndex F} (A : RelativeStageData C hηζ c α) :
    A.map A le_rfl = BoundedLatticeHom.id _ := by
  apply DFunLike.ext
  intro a
  apply A.iso.injective
  simp

/-- Conjugated maps compose coherently.
Source: Proposition 7.21, pp. 56--57. Proof: cancel the middle isomorphism and use composition
of the original relative maps. -/
theorem map_comp {α β γ : InsertionChainIndex F}
    (A : RelativeStageData C hηζ c α) (B : RelativeStageData C hηζ c β)
    (D : RelativeStageData C hηζ c γ) (hab : α ≤ β) (hbc : β ≤ γ) :
    A.map D (hab.trans hbc) = (B.map D hbc).comp (A.map B hab) := by
  apply DFunLike.ext
  intro a
  apply D.iso.injective
  simp only [BoundedLatticeHom.comp_apply, iso_map]
  rw [C.relativeMap_comp hηζ c hab hbc]
  rfl

/-- The reconstructed carrier inherits ccc from its comparison interval.
Source: Proposition 7.21, pp. 56--57. Proof: pull ccc back along the comparison isomorphism. -/
theorem ccc {α : InsertionChainIndex F} (A : RelativeStageData C hηζ c α) :
    BooleanAlgebra.IsCCC A.stage.Carrier :=
  BooleanAlgebra.isCCC_of_injective_inf_bot A.iso A.iso.injective A.iso.map_bot
    A.iso.map_inf (C.relativeCarrier_ccc hηζ c α)

/-- A seed stage is a comparison stage at every index before the seed.
Source: the padding in Proposition 7.21, pp. 56--57. -/
noncomputable def seed (S : InsertionStage.{u})
    (E : S.Carrier ≃o BooleanInterval (C.embedding hηζ c))
    (hS : IsDenseSubalgebra S.dense) (α : InsertionChainIndex F) (hα : α ≤ ζ) :
    RelativeStageData C hηζ c α where
  stage := S
  iso := E.trans (C.intervalIndexIso c hηζ (hηζ.trans (le_max_left ζ α))
    (max_eq_left hα).symm)
  dense := hS

/-- All maps between seed comparison stages are the identity on the seed carrier.
Source: the padding in Proposition 7.21, pp. 56--57.
Proof: the original interval maps are identities after the equal-index identifications. -/
theorem seed_map (S : InsertionStage.{u})
    (E : S.Carrier ≃o BooleanInterval (C.embedding hηζ c))
    (hS : IsDenseSubalgebra S.dense) {α β : InsertionChainIndex F}
    (hα : α ≤ ζ) (hβ : β ≤ ζ) (hab : α ≤ β) :
    (seed S E hS α hα).map (seed S E hS β hβ) hab = BoundedLatticeHom.id S.Carrier := by
  apply DFunLike.ext
  intro a
  change E.symm ((C.intervalIndexIso c hηζ (hηζ.trans (le_max_left ζ β))
    (max_eq_left hβ).symm).symm
    (C.intervalMap c (hηζ.trans (le_max_left ζ α)) (hηζ.trans (le_max_left ζ β))
      (max_le_max_left ζ hab)
      (C.intervalIndexIso c hηζ (hηζ.trans (le_max_left ζ α))
        (max_eq_left hα).symm (E a)))) = a
  rw [C.intervalMap_indexIso hηζ c]
  exact E.symm_apply_apply a

/-- The image of the designated algebra in the actual comparison interval.
Source: Proposition 7.21, pp. 56--57. -/
noncomputable def image {α : InsertionChainIndex F} (A : RelativeStageData C hηζ c α) :
    BooleanSubalgebra (C.relativeCarrier hηζ c α) :=
  A.stage.dense.map (A.iso : BoundedLatticeHom _ _)

/-- The transported designated algebra is dense.
Source: Proposition 7.21, pp. 56--57. Proof: transport an approximation of the inverse image. -/
theorem image_dense {α : InsertionChainIndex F} (A : RelativeStageData C hηζ c α) :
    IsDenseSubalgebra A.image := by
  intro x hx
  have hx' : ⊥ < A.iso.symm x := by
    simpa only [A.iso.symm.map_bot] using A.iso.symm.strictMono hx
  obtain ⟨a, ha, hapos, hax⟩ := A.dense (A.iso.symm x) hx'
  refine ⟨A.iso a, ⟨a, ha, rfl⟩, ?_, ?_⟩
  · simpa only [A.iso.map_bot] using A.iso.strictMono hapos
  · simpa only [A.iso.apply_symm_apply] using A.iso.monotone hax

/-- At a limit after the seed take the actual interval and the closure of all earlier dense
images. This definition needs no prior monotonicity assertion.
Source: the limit construction in Proposition 7.21, pp. 56--57. -/
noncomputable def limit {δ : InsertionChainIndex F} (hζδ : ζ < δ)
    (hδ : Order.IsSuccLimit δ) (A : ∀ β, β < δ → RelativeStageData C hηζ c β) :
    RelativeStageData C hηζ c δ where
  stage :=
    { Carrier := C.relativeCarrier hηζ c δ
      dense := BooleanSubalgebra.closure
        {x | ∃ (β : InsertionChainIndex F) (hβ : β < δ)
          (d : C.relativeCarrier hηζ c β),
          d ∈ (A β hβ).image ∧ C.relativeMap hηζ c hβ.le d = x} }
  iso := OrderIso.refl _
  dense := by
    have hd := C.relative_union_orderDense hηζ c hζδ hδ
      (fun β hβ ↦ (A β hβ).image) (fun β hβ ↦ (A β hβ).image_dense)
    intro x hx
    obtain ⟨a, ha, hapos, hax⟩ := hd x hx
    exact ⟨a, BooleanSubalgebra.subset_closure ha, hapos, hax⟩

/-- Every earlier designated dense element belongs to the generated limit algebra.
Source: the limit construction in Proposition 7.21, pp. 56--57.
Proof: its transported image is one of the closure generators. -/
theorem limit_map_mem {δ : InsertionChainIndex F} (hζδ : ζ < δ)
    (hδ : Order.IsSuccLimit δ) (A : ∀ β, β < δ → RelativeStageData C hηζ c β)
    (α : InsertionChainIndex F) (hα : α < δ) (a : (A α hα).stage.Carrier)
    (ha : a ∈ (A α hα).stage.dense) :
    (A α hα).map (limit hζδ hδ A) hα.le a ∈ (limit hζδ hδ A).stage.dense := by
  apply BooleanSubalgebra.subset_closure
  exact ⟨α, hα, (A α hα).iso a, ⟨a, ha, rfl⟩, rfl⟩

/-- Once the earlier dense algebras increase, every element of the designated limit algebra
comes from an earlier dense stage.
Source: the limit construction in Proposition 7.21, pp. 56--57.
Proof: the union is already a Boolean subalgebra. Bottom and complement come from one stage;
for either binary operation move both representatives to their maximum proper index, using
dense inclusion. Composition identifies the resulting representative with the requested element.
Thus the Boolean closure of the union is the union itself. -/
theorem limit_union {δ : InsertionChainIndex F} (hζδ : ζ < δ)
    (hδ : Order.IsSuccLimit δ) (A : ∀ β, β < δ → RelativeStageData C hηζ c β)
    (hA : ∀ (α β : InsertionChainIndex F) (hα : α < δ) (hβ : β < δ) (hab : α ≤ β)
      (a : (A α hα).stage.Carrier), a ∈ (A α hα).stage.dense →
        (A α hα).map (A β hβ) hab a ∈ (A β hβ).stage.dense)
    (a : (limit hζδ hδ A).stage.Carrier) (ha : a ∈ (limit hζδ hδ A).stage.dense) :
    ∃ (α : InsertionChainIndex F) (hα : α < δ) (x : (A α hα).stage.Carrier),
      x ∈ (A α hα).stage.dense ∧ (A α hα).map (limit hζδ hδ A) hα.le x = a := by
  let L := limit hζδ hδ A
  let U : BooleanSubalgebra L.stage.Carrier :=
    { carrier := {y | ∃ (α : InsertionChainIndex F) (hα : α < δ)
        (x : (A α hα).stage.Carrier), x ∈ (A α hα).stage.dense ∧
          (A α hα).map L hα.le x = y}
      bot_mem' := by
        obtain ⟨α, hα⟩ := hδ.nonempty_Iio
        exact ⟨α, hα, ⊥, (A α hα).stage.dense.bot_mem, map_bot _⟩
      compl_mem' := by
        rintro y ⟨α, hα, x, hx, rfl⟩
        exact ⟨α, hα, xᶜ, (A α hα).stage.dense.compl_mem hx, map_compl' _ _⟩
      supClosed' := by
        rintro y ⟨α, hα, x, hx, rfl⟩ z ⟨β, hβ, w, hw, rfl⟩
        let γ := max α β
        have hγ : γ < δ := max_lt hα hβ
        let x' := (A α hα).map (A γ hγ) (le_max_left α β) x
        let w' := (A β hβ).map (A γ hγ) (le_max_right α β) w
        refine ⟨γ, hγ, x' ⊔ w', (A γ hγ).stage.dense.sup_mem
          (hA α γ hα hγ (le_max_left α β) x hx)
          (hA β γ hβ hγ (le_max_right α β) w hw), ?_⟩
        rw [map_sup]
        congr 1
        · exact (DFunLike.congr_fun ((A α hα).map_comp (A γ hγ) L
            (le_max_left α β) hγ.le) x).symm
        · exact (DFunLike.congr_fun ((A β hβ).map_comp (A γ hγ) L
            (le_max_right α β) hγ.le) w).symm
      infClosed' := by
        rintro y ⟨α, hα, x, hx, rfl⟩ z ⟨β, hβ, w, hw, rfl⟩
        let γ := max α β
        have hγ : γ < δ := max_lt hα hβ
        let x' := (A α hα).map (A γ hγ) (le_max_left α β) x
        let w' := (A β hβ).map (A γ hγ) (le_max_right α β) w
        refine ⟨γ, hγ, x' ⊓ w', (A γ hγ).stage.dense.inf_mem
          (hA α γ hα hγ (le_max_left α β) x hx)
          (hA β γ hβ hγ (le_max_right α β) w hw), ?_⟩
        rw [map_inf]
        congr 1
        · exact (DFunLike.congr_fun ((A α hα).map_comp (A γ hγ) L
            (le_max_left α β) hγ.le) x).symm
        · exact (DFunLike.congr_fun ((A β hβ).map_comp (A γ hγ) L
            (le_max_right α β) hγ.le) w).symm }
  have hLU : L.stage.dense ≤ U := by
    apply BooleanSubalgebra.closure_le.mpr
    rintro y ⟨α, hα, d, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨α, hα, x, hx, rfl⟩
  exact hLU ha

/-- The original successor rule restricts to relative intervals, also when the two endpoint
indices are supplied by equal comparison indices.
Source: Lemma 7.19 and Proposition 7.21, pp. 55--57.
Proof: substitute the two index equalities, apply the recorded rebased step, and change only the
interval bound using the original composition equation. The bound change has identity value map. -/
theorem exists_original_successor {α β : InsertionChainIndex F}
    (hηα : η ≤ α) (hηβ : η ≤ β) (hαβ : α ≤ β)
    (γ : F.Index) (hα : α = (γ : InsertionChainIndex F))
    (hβ : β = Order.succ (γ : InsertionChainIndex F))
    (S : InsertionStage.{u}) (E : S.Carrier ≃o BooleanInterval (C.embedding hηα c))
    (hS : IsDenseSubalgebra S.dense) :
    ∃ (q : BooleanInsertionParameters S.Carrier (F.G γ))
      (e : (booleanInsertion q).Carrier ≃o BooleanInterval (C.embedding hηβ c)),
      q.oldDense = S.dense ∧ q.generators = (C.successor γ).parameters.generators ∧
        ∀ a : S.Carrier, (e ((booleanInsertion q).old a) : (C.stage β).Carrier) =
          C.embedding hαβ (E a : (C.stage α).Carrier) := by
  subst α
  subst β
  obtain ⟨q, e, hqD, hqG, he⟩ := (C.successor γ).exists_rebased
    (C.embedding hηα c) S E hS
  have hb : C.embedding hαβ (C.embedding hηα c) = C.embedding hηβ c := by
    rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
  let eb := Set.orderIsoOfEq (BooleanInterval (C.embedding hαβ (C.embedding hηα c)))
    (BooleanInterval (C.embedding hηβ c)) (congrArg Set.Iic hb)
  exact ⟨q, e.trans eb, hqD, hqG, he⟩

/-- A successor after the seed has a literal insertion presentation with the right old algebra
and generators, and its adjacent conjugated map is the actual insertion map.
Source: Lemma 7.19 and Proposition 7.21, pp. 55--57.
Proof: use the recorded original successor step and the rebased interval theorem. The commuting
square identifies its old map with the conjugated relative map; Proposition 7.3 gives density. -/
theorem exists_successor (hC : C.IsSourceCompatible) (γ : F.Index)
    (hζγ : ζ ≤ (γ : InsertionChainIndex F))
    (A : RelativeStageData C hηζ c γ) :
    ∃ B : RelativeStageData C hηζ c (Order.succ (γ : InsertionChainIndex F)),
      ∃ step : InsertionChainStep A.stage B.stage γ
        (A.map B (show (γ : InsertionChainIndex F) ≤ Order.succ (γ : InsertionChainIndex F)
          from Order.le_succ (γ : InsertionChainIndex F))),
        step.parameters.oldDense = A.stage.dense ∧
          step.parameters.generators = F.GGenerators γ := by
  have hs : (γ : InsertionChainIndex F) ≤ Order.succ (γ : InsertionChainIndex F) := Order.le_succ _
  obtain ⟨q, e, hqD, hqG, he⟩ := exists_original_successor
    (hηζ.trans (le_max_left ζ (γ : InsertionChainIndex F)))
    (hηζ.trans (le_max_left ζ (Order.succ (γ : InsertionChainIndex F)))) (max_le_max_left ζ hs)
    γ (max_eq_right hζγ) (max_eq_right (hζγ.trans hs)) A.stage A.iso A.dense
  let B : RelativeStageData C hηζ c (Order.succ (γ : InsertionChainIndex F)) :=
    { stage := (booleanInsertion q).toStage
      iso := e
      dense := (booleanInsertion_properties q).2.2.1 }
  have hm : A.map B hs = (booleanInsertion q).old := by
    apply DFunLike.ext
    intro a
    apply B.iso.injective
    rw [A.iso_map B hs a]
    apply Subtype.val_injective
    exact (he a).symm
  exact ⟨B, ⟨q, rfl, hm⟩, hqD, hqG.trans (hC.2 γ)⟩

end RelativeStageData

end Paper
