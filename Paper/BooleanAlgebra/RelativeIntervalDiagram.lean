import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.CompletionInterval
import Paper.BooleanAlgebra.CCCEmbedding
import Paper.BooleanAlgebra.DenseSubalgebra

/-! # The clipped diagram of relative intervals

Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.InsertionChain

universe u

variable {F : TestFamily.{u}} (C : InsertionChain F)
  {η ζ : InsertionChainIndex F} (hηζ : η ≤ ζ) (c : (C.stage η).Carrier)

/-- The actual relative carrier at `max ζ α`, used to pad the relative chain before its seed.
Source: the relative-chain construction in Proposition 7.21, pp. 56--57. -/
abbrev relativeCarrier (α : InsertionChainIndex F) :=
  BooleanInterval (C.embedding (hηζ.trans (le_max_left ζ α)) c)

/-- An interval comparison induced by equality of its ambient stage indices.
Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57. -/
noncomputable def intervalIndexIso {α β : InsertionChainIndex F}
    (hηα : η ≤ α) (hηβ : η ≤ β) (h : α = β) :
    BooleanInterval (C.embedding hηα c) ≃o BooleanInterval (C.embedding hηβ c) := by
  subst β
  exact OrderIso.refl _

/-- Restriction of an original stage embedding to relative intervals.
Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57. -/
noncomputable def intervalMap {α β : InsertionChainIndex F}
    (hηα : η ≤ α) (hηβ : η ≤ β) (h : α ≤ β) :
    BoundedLatticeHom (BooleanInterval (C.embedding hηα c))
      (BooleanInterval (C.embedding hηβ c)) where
  toFun x := ⟨C.embedding h x.val, by
    have hb : C.embedding h (C.embedding hηα c) = C.embedding hηβ c := by
      rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
    change C.embedding h x.val ≤ C.embedding hηβ c
    rw [← hb]
    exact OrderHomClass.monotone (C.embedding h) x.property⟩
  map_sup' x y := Subtype.ext (map_sup (C.embedding h) x.val y.val)
  map_inf' x y := Subtype.ext (map_inf (C.embedding h) x.val y.val)
  map_bot' := Subtype.ext (map_bot (C.embedding h))
  map_top' := by
    apply Subtype.ext
    change C.embedding h (C.embedding hηα c) = C.embedding hηβ c
    rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]

/-- Equal-index interval maps commute with the canonical index identifications.
Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57.
Proof: substitute the index equalities; the original identity map remains. -/
theorem intervalMap_indexIso {α β : InsertionChainIndex F}
    (hηα : η ≤ α) (hηβ : η ≤ β) (hαβ : α ≤ β)
    (hα : ζ = α) (hβ : ζ = β) (x : BooleanInterval (C.embedding hηζ c)) :
    (C.intervalIndexIso c hηζ hηβ hβ).symm
      (C.intervalMap c hηα hηβ hαβ (C.intervalIndexIso c hηζ hηα hα x)) = x := by
  subst α
  subst β
  apply Subtype.ext
  change C.embedding (le_refl ζ) x.val = x.val
  rw [C.embedding_id]
  rfl

/-- Restriction of the original embedding to the clipped relative intervals.
Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57. -/
noncomputable def relativeMap {α β : InsertionChainIndex F} (h : α ≤ β) :
    BoundedLatticeHom (C.relativeCarrier hηζ c α) (C.relativeCarrier hηζ c β) :=
  C.intervalMap c (hηζ.trans (le_max_left ζ α)) (hηζ.trans (le_max_left ζ β))
    (max_le_max_left ζ h)

/-- Relative maps are injective, including zero bounds.
Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57.
Proof: apply injectivity of the original stage embedding to the ambient values. -/
theorem relativeMap_injective {α β : InsertionChainIndex F} (h : α ≤ β) :
    Function.Injective (C.relativeMap hηζ c h) := by
  intro x y hxy
  exact Subtype.ext (C.embedding_injective _ (congrArg Subtype.val hxy))

/-- Identity in the clipped relative diagram.
Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57.
Proof: the ambient map is the original identity map. -/
@[simp] theorem relativeMap_id (α : InsertionChainIndex F) :
    C.relativeMap hηζ c (le_refl α) = BoundedLatticeHom.id _ := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  change C.embedding _ x.val = x.val
  rw [C.embedding_id]
  rfl

/-- Composition in the clipped relative diagram.
Source: Definition 7.6 and Proposition 7.21, pp. 46--49 and 56--57.
Proof: evaluate the original composition identity on the ambient value. -/
theorem relativeMap_comp {α β γ : InsertionChainIndex F} (hab : α ≤ β) (hbc : β ≤ γ) :
    C.relativeMap hηζ c (hab.trans hbc) =
      (C.relativeMap hηζ c hbc).comp (C.relativeMap hηζ c hab) := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  change C.embedding _ x.val = C.embedding _ (C.embedding _ x.val)
  rw [C.embedding_comp (max_le_max_left ζ hab) (max_le_max_left ζ hbc)]
  rfl

/-- Every relative carrier is ccc.
Source: Proposition 7.3 and the interval construction in Proposition 7.21, pp. 44--45, 56--57.
Proof: the subtype inclusion preserves bottom and meet and is injective. -/
theorem relativeCarrier_ccc (α : InsertionChainIndex F) :
    BooleanAlgebra.IsCCC (C.relativeCarrier hηζ c α) :=
  BooleanAlgebra.isCCC_of_injective_inf_bot Subtype.val Subtype.val_injective rfl
    (fun _ _ ↦ rfl) (C.stage_ccc _)

/-- Dense algebras on the proper clipped intervals have a dense union at a later limit.
Source: the limit construction in Proposition 7.21, pp. 56--57.
Proof: approximate a positive limit element by an original dense element and represent it at an
old stage. Raise that stage above the seed; injectivity reflects its bound and positivity.
Approximate it in the new dense algebra there, then transport that approximation to the limit. -/
theorem relative_union_orderDense {δ : InsertionChainIndex F} (hζδ : ζ < δ)
    (hδ : Order.IsSuccLimit δ)
    (D : ∀ β, β < δ → BooleanSubalgebra (C.relativeCarrier hηζ c β))
    (hD : ∀ β (hβ : β < δ), IsDenseSubalgebra (D β hβ)) :
    IsOrderDense {x : C.relativeCarrier hηζ c δ |
      ∃ (β : InsertionChainIndex F) (hβ : β < δ) (d : C.relativeCarrier hηζ c β),
        d ∈ D β hβ ∧ C.relativeMap hηζ c hβ.le d = x} := by
  intro x hx
  have hδ' : Order.IsSuccLimit (max ζ δ) := by
    simpa only [max_eq_right hζδ.le] using hδ
  obtain ⟨a, ha, hapos, hax⟩ := C.stage_dense (max ζ δ) x.val hx
  obtain ⟨α, hαδ, a₀, ha₀, ha₀a⟩ := C.limit_union (max ζ δ) hδ' a ha
  have hαδ' : α < δ := by simpa only [max_eq_right hζδ.le] using hαδ
  let β := max ζ α
  have hβδ : β < δ := max_lt hζδ hαδ'
  have hαβ : α ≤ max ζ β := (le_max_right ζ α).trans (le_max_right ζ β)
  let b : (C.stage (max ζ β)).Carrier := C.embedding hαβ a₀
  have hb : C.embedding (max_le_max_left ζ hβδ.le) b = a := by
    rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
    exact ha₀a
  have hc : C.embedding (max_le_max_left ζ hβδ.le)
      (C.embedding (hηζ.trans (le_max_left ζ β)) c) =
      C.embedding (hηζ.trans (le_max_left ζ δ)) c := by
    rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
  have hble : b ≤ C.embedding (hηζ.trans (le_max_left ζ β)) c := by
    apply inf_eq_left.mp
    apply C.embedding_injective (max_le_max_left ζ hβδ.le)
    rw [map_inf]
    apply inf_eq_left.mpr
    rw [hb, hc]
    exact hax.trans x.property
  have hbpos : ⊥ < b := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    have : a = ⊥ := by rw [← hb, hz, map_bot]
    exact (ne_of_gt hapos) this
  let b' : C.relativeCarrier hηζ c β := ⟨b, hble⟩
  obtain ⟨d, hd, hdpos, hdb⟩ := hD β hβδ b' hbpos
  refine ⟨C.relativeMap hηζ c hβδ.le d, ⟨β, hβδ, d, hd, rfl⟩, ?_, ?_⟩
  · apply bot_lt_iff_ne_bot.mpr
    intro hz
    have hd0 : d = ⊥ := (C.relativeMap_injective hηζ c hβδ.le)
      (hz.trans (map_bot _).symm)
    exact (ne_of_gt hdpos) hd0
  · change C.embedding _ d.val ≤ x.val
    calc
      C.embedding _ d.val ≤ C.embedding _ b :=
        OrderHomClass.monotone (C.embedding _) hdb
      _ = a := hb
      _ ≤ x.val := hax

end Paper.InsertionChain
