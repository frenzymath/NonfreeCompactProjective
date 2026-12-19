import Mathlib.Order.BooleanSubalgebra
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.Regular
import Paper.BooleanAlgebra.CountableCofinalUnion
import Paper.BooleanAlgebra.RegularCardinalUnion
import Paper.Ordinal.ContinuousCofinal

/-!
# Continuous unions of regular ccc Boolean algebras

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 7.10
(Continuous regular unions), p. 48.

The stages are Boolean subalgebras of their union `B`, indexed by the ordinals
strictly below `δ`. The covering hypothesis identifies `B` with the literal union
of their carriers. Continuity says that every element at a nonzero limit stage
already belongs to a strictly earlier stage; monotonicity gives the converse.
-/

universe u v

namespace Paper.BooleanAlgebra

/-- A nonempty continuous increasing chain of ccc Boolean algebras with regular
inclusions has a ccc union, and every stage is regular in that union.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 7.10
(Continuous regular unions), p. 48.

Here `B` denotes the union itself: `hcover` means that its underlying set is
`⋃ α, (A α : Set B)`. Every stage has the inherited Boolean operations, so no
completion or closure under infinite joins is imposed. `Order.IsSuccLimit ξ.1`
means that the ordinal labeling `ξ` is a nonzero limit ordinal. The one-sided
element condition in `hcontinuous`, together with `hmono`, is exactly equality
of that stage with the union of all earlier stages.

Proof: First fix a maximal antichain `M` in `A α` and a positive element `b` of
`B`. By `hcover`, `b` belongs to some stage. Take the larger of that index and
`α`, called `β`. Regularity of `A α ⊆ A β` says that the image of `M` is maximal
in `A β`, so one of its members has positive meet with `b`. The inclusion into
`B` preserves positivity and disjointness and is injective, so this proves that
the image of `M` is a maximal antichain in `B`. Thus each stage is regular in `B`.

For ccc, if `δ` is a successor, its last stage is all of `B` by monotonicity and
the covering condition, and that stage is ccc. Otherwise `δ` is a nonzero limit.
If its cofinality is countable, choose a countable cofinal list of stages. Any
antichain in `B` is the union of its intersections with those stages. Each
intersection is countable by the stage's ccc, and their countable union is
countable. If the cofinality is greater than `ℵ₁`, an uncountable antichain would
have a subset of size `ℵ₁`. Choose a stage for each of these elements. Those
`ℵ₁` indices are bounded below `δ`, putting the entire subset in one ccc stage,
a contradiction.

It remains to consider cofinality `ℵ₁`. Suppose that `(b_ξ)_{ξ < ω₁}` is an
injectively indexed positive antichain in `B`, and choose a cofinal list
`(ρ_ξ)_{ξ < ω₁}` in `δ`. Recursively take `α₀ = 0`; at a successor choose
`α_{ξ+1}` strictly above `α_ξ`, `ρ_ξ`, and a stage containing `b_ξ`; and at a
nonzero limit `η < ω₁` take `α_η = sup_{ξ < η} α_ξ`. The latter supremum is
below `δ` because `η` is countable and `cf(δ) = ℵ₁`. These indices are strictly
increasing and cofinal. For `L_ξ = A_{α_ξ}`, continuity of `A` and cofinality of
the indices below each `α_η` give `L_η = ⋃_{ξ < η} L_ξ` at each nonzero limit,
and `b_ξ ∈ L_{ξ+1}`.

For every nonzero limit `ξ < ω₁`, Lemma 7.8 gives a positive reduction `a_ξ` of
`b_ξ` to `L_ξ`. Thus every positive element of `L_ξ` below `a_ξ` meets `b_ξ`
positively. Continuity supplies `f(ξ) < ξ` with `a_ξ ∈ L_{f(ξ)}`. The nonzero
limits form a club in `ω₁`: they are unbounded since `ξ + ω < ω₁`, and closed
under nonempty suprema below `ω₁`. This club is stationary since two clubs
intersect. Lemma 7.9, the pressing-down lemma, therefore gives a stationary set
`S` and a fixed `β` with `f(ξ) = β` on `S`. The set `S` is uncountable because
every countable subset of `ω₁` is bounded and misses a tail club.

All these reductions lie in the ccc algebra `L_β`. There must be indices
`ξ < η` in `S` with `a_ξ ⊓ a_η > 0`: otherwise positivity makes the reductions
distinct, and they form an uncountable antichain in `L_β`. Their positive meet
belongs to `L_β ⊆ L_ξ` and is below `a_ξ`. The first reduction gives
`e = b_ξ ⊓ a_ξ ⊓ a_η > 0`. Since `b_ξ ∈ L_{ξ+1}` and `ξ + 1 ≤ η`, this `e`
belongs to `L_η` and is below `a_η`. The second reduction gives `e ⊓ b_η > 0`,
contradicting disjointness of `b_ξ` and `b_η`. Hence `B` is ccc in the remaining
case as well.
-/
theorem isCCC_and_regular_of_continuous_chain {B : Type u} [BooleanAlgebra B]
    {δ : Ordinal.{v}} (hδ : 0 < δ) (A : Set.Iio δ → BooleanSubalgebra B)
    (hmono : Monotone A) (hccc : ∀ α, IsCCC (A α))
    (hregular : ∀ (α β : Set.Iio δ) (h : α ≤ β),
      IsRegularEmbedding (BooleanSubalgebra.inclusion (hmono h)))
    (hcontinuous : ∀ ξ : Set.Iio δ, Order.IsSuccLimit ξ.1 →
      ∀ b ∈ A ξ, ∃ η : Set.Iio δ, η < ξ ∧ b ∈ A η)
    (hcover : ∀ b : B, ∃ α : Set.Iio δ, b ∈ A α) :
    IsCCC B ∧ ∀ α : Set.Iio δ, IsRegularEmbedding (A α).subtype := by
  classical
  have hreg : ∀ α : Set.Iio δ, IsRegularEmbedding (A α).subtype := by
    intro α
    refine ⟨(A α).subtype_injective, ?_⟩
    intro M hM
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ hzero
      exact hM.1.1 a ha (Subtype.ext hzero)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hne
      exact disjoint_iff.mpr (congrArg Subtype.val
        (disjoint_iff.mp (hM.1.2 ha ha' (fun h ↦ hne (congrArg Subtype.val h)))))
    · intro b hb
      obtain ⟨β, hbβ⟩ := hcover b
      let γ := max α β
      let bγ : A γ := ⟨b, hmono (le_max_right α β) hbβ⟩
      have hbγ : bγ ≠ ⊥ := fun h ↦ hb (congrArg Subtype.val h)
      obtain ⟨aγ, ⟨a, ha, rfl⟩, hba⟩ :=
        ((hregular α γ (le_max_left α β)).2 M hM).2 bγ hbγ
      refine ⟨a, ⟨a, ha, rfl⟩, ?_⟩
      intro hzero
      exact hba (Subtype.ext hzero)
  refine ⟨?_, hreg⟩
  by_cases hsmall : δ.cof ≤ Cardinal.aleph0
  · apply isCCC_of_countable_cofinal_chain A hmono hccc hcover
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, ← Cardinal.lift_aleph0.{v + 1, v}]
    exact Cardinal.lift_le.mpr hsmall
  · have hbig : Cardinal.aleph0 < δ.cof := lt_of_not_ge hsmall
    have hδlim : Order.IsSuccLimit δ :=
      Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans hbig)
    obtain ⟨f, hf, hfcof⟩ := Paper.exists_normal_cofinal_map hδlim
    have hcofreg := Cardinal.isRegular_cof hδlim
    have hc : Order.cof (Set.Iio δ.cof.ord) = Cardinal.lift.{v + 1} δ.cof := by
      rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hcofreg.cof_ord]
    have : IsRegularCardinalOrder (Set.Iio δ.cof.ord) := by
      refine ⟨?_⟩
      rw [hc, ← Cardinal.lift_ord, Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
    have : Nonempty (Set.Iio δ.cof.ord) := ⟨⟨0, hcofreg.ord_pos⟩⟩
    have hI : Cardinal.aleph0 < Order.cof (Set.Iio δ.cof.ord) := by
      rw [hc, ← Cardinal.lift_aleph0.{v + 1, v}]
      exact Cardinal.lift_lt.mpr hbig
    apply isCCC_of_regular_cardinal_chain hI (fun i ↦ A (f i))
      (hmono.comp hf.monotone) (fun i ↦ hccc (f i)) (fun i ↦ hreg (f i))
    · intro i hi b hb
      have hfi : Order.IsSuccLimit (f i).1 :=
        (hf.map_isSuccLimit hi).subtypeVal (isLowerSet_Iio δ)
      obtain ⟨η, hη, hbη⟩ := hcontinuous (f i) hfi b hb
      obtain ⟨j, hji, hηj⟩ := (hf.lt_iff_exists_lt hi).mp hη
      exact ⟨j, hji, hmono hηj.le hbη⟩
    · intro b
      obtain ⟨i, hi⟩ := hcover b
      obtain ⟨_, ⟨j, rfl⟩, hij⟩ := hfcof i
      exact ⟨j, hmono hij hi⟩

end Paper.BooleanAlgebra
