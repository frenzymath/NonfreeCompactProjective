import Paper.BooleanAlgebra.InsertionChain
import Paper.BooleanAlgebra.DenseSubalgebra

/-! # Density of reconstructed intervals at a limit stage

Source: the limit paragraph of Proposition 7.21, printed pp. 56--57 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.InsertionChain

universe u

/-- Dense algebras of the earlier relative intervals have dense union in a
limit interval, even when unrelated to the original designated dense algebras.

Source: Proposition 7.21, pp. 56--57.

Proof: take positive `x` in the limit interval. Original stage density gives
positive `a` in the original limit dense algebra below `x`. Its limit-union
clause gives an earlier representative. Increase that stage to the maximum
of it and the prescribed seed. The transported representative stays positive
by injectivity. It lies in the relative interval there: its final image lies
below the final bound, composition identifies the transported bound, and
injectivity of the stage map reflects order. Density of the newly chosen
algebra there supplies a positive `d` below this representative. Its image
lies in the displayed union, stays positive by injectivity, and lies below
`x`. This includes a final limit, a zero bound, and a seed after the original
representative's stage. No inclusion in the original dense algebras is used. -/
theorem interval_union_orderDense {F : TestFamily.{u}} (C : InsertionChain F)
    {η ζ δ : InsertionChainIndex F} (hηζ : η ≤ ζ) (hζδ : ζ < δ)
    (hδ : Order.IsSuccLimit δ) (c : (C.stage η).Carrier)
    (D : ∀ β (hηβ : η ≤ β),
      BooleanSubalgebra (BooleanInterval (C.embedding hηβ c)))
    (hD : ∀ β (hηβ : η ≤ β), ζ ≤ β → IsDenseSubalgebra (D β hηβ)) :
    IsOrderDense
      {x : BooleanInterval (C.embedding (hηζ.trans hζδ.le) c) |
        ∃ (β : InsertionChainIndex F) (hηβ : η ≤ β) (hβδ : β < δ),
          ζ ≤ β ∧ ∃ d ∈ D β hηβ,
            C.embedding hβδ.le (d : (C.stage β).Carrier) = x.val} := by
  intro x hx
  obtain ⟨a, ha, hapos, hax⟩ := C.stage_dense δ x.val hx
  obtain ⟨α, hαδ, a₀, ha₀, ha₀a⟩ := C.limit_union δ hδ a ha
  let β := max ζ α
  have hζβ : ζ ≤ β := le_max_left _ _
  have hαβ : α ≤ β := le_max_right _ _
  have hηβ : η ≤ β := hηζ.trans hζβ
  have hβδ : β < δ := max_lt hζδ hαδ
  let b : (C.stage β).Carrier := C.embedding hαβ a₀
  have hb : C.embedding hβδ.le b = a := by
    rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
    exact ha₀a
  have hc : C.embedding hβδ.le (C.embedding hηβ c) =
      C.embedding (hηζ.trans hζδ.le) c := by
    rw [← BoundedLatticeHom.comp_apply, ← C.embedding_comp]
  have hble : b ≤ C.embedding hηβ c := by
    apply inf_eq_left.mp
    apply C.embedding_injective hβδ.le
    rw [map_inf]
    apply inf_eq_left.mpr
    rw [hb, hc]
    exact hax.trans x.property
  have hbpos : ⊥ < b := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    have : a = ⊥ := by rw [← hb, hz, map_bot]
    exact (ne_of_gt hapos) this
  let b' : BooleanInterval (C.embedding hηβ c) := ⟨b, hble⟩
  obtain ⟨d, hd, hdpos, hdb⟩ := hD β hηβ hζβ b' hbpos
  let z : BooleanInterval (C.embedding (hηζ.trans hζδ.le) c) :=
    ⟨C.embedding hβδ.le d.val, by
      rw [← hc]
      exact OrderHomClass.monotone (C.embedding hβδ.le) d.property⟩
  refine ⟨z, ⟨β, hηβ, hβδ, hζβ, d, hd, rfl⟩, ?_, ?_⟩
  · apply bot_lt_iff_ne_bot.mpr
    intro hz
    have hd0 : d = ⊥ := by
      apply Subtype.ext
      apply C.embedding_injective hβδ.le
      have heq := congrArg Subtype.val hz
      exact heq.trans (map_bot _).symm
    exact (ne_of_gt hdpos) hd0
  · change C.embedding hβδ.le d.val ≤ x.val
    calc
      C.embedding hβδ.le d.val ≤ C.embedding hβδ.le b :=
        OrderHomClass.monotone (C.embedding hβδ.le) hdb
      _ = a := hb
      _ ≤ x.val := hax

end Paper.InsertionChain
