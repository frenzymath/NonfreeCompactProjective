import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.RegularIdeal

/-!
# Representing a completion by its regular ideals

Source: Proposition 6.5, p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`,
the uniqueness paragraph. Elements correspond to ideals of old elements below them.
-/

universe u v

namespace Paper

open Paper.BooleanAlgebra

/-- Each completion is order isomorphic to the fixed-ideal carrier, with the indicated cut map.

Source: Proposition 6.5, p. 37, the uniqueness paragraph.
Proof: Put `Iₓ = {a | i(a) ≤ x}`. These are ideals. Their inclusion reflects order: if
`x ≰ y`, density gives a positive embedded element below `x ⊓ yᶜ`, contradicting
`Iₓ ⊆ Iᵧ`. Hence `x` is the join of the images of `Iₓ`. Testing disjointness against
this join shows `Iₓᗮ = I₍xᶜ₎`, and therefore each cut is regular. Conversely, for regular
`I` let `y` be the join of its images. Every member of `I` lies in `Iᵧ`. If `i(a) ≤ y`,
then for each `b ∈ Iᗮ` all joined elements lie below `i(b)ᶜ`, whence `i(a) ≤ i(b)ᶜ`.
Injectivity reflects disjointness, so `a ∈ Iᗮᗮ = I`. These two assignments are inverse
and the cut map preserves and reflects order. The proof uses the defining upper-bound
property of the join directly for the annihilator calculation.
-/
theorem completion_regularIdeal_orderIso {A : Type u} [BooleanAlgebra A]
    (C : BooleanCompletionData.{u, v} A) :
    ∃ e : C.Carrier ≃o RegularIdeal A,
      ∀ (x : C.Carrier) (a : A), a ∈ (e x).val ↔ C.embedding a ≤ x := by
  classical
  let cut : C.Carrier → Order.Ideal A := fun x ↦
    { carrier := {a | C.embedding a ≤ x}
      lower' := fun a b hab hb ↦ (OrderHomClass.mono C.embedding hab).trans hb
      nonempty' := ⟨⊥, by simp⟩
      directed' := fun a ha b hb ↦
        ⟨a ⊔ b, by simpa only [Set.mem_ofPred_eq, map_sup] using sup_le ha hb,
          le_sup_left, le_sup_right⟩ }
  have horder (x y : C.Carrier) : cut x ≤ cut y ↔ x ≤ y := by
    constructor
    · intro h
      apply disjoint_compl_right_iff.mp
      rw [disjoint_iff]
      by_contra hn
      obtain ⟨_, ⟨a, rfl⟩, hpos, ha⟩ := C.orderDense _ (bot_lt_iff_ne_bot.mpr hn)
      have hay : C.embedding a ≤ y := h (ha.trans inf_le_left)
      exact hpos.not_ge
        ((le_inf hay (ha.trans inf_le_right)).trans (BooleanAlgebra.inf_compl_le_bot y))
    · intro h a ha
      exact ha.trans h
  have hsup (x : C.Carrier) : sSup (C.embedding '' (cut x : Set A)) = x := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨a, ha, rfl⟩
      exact ha
    · apply (horder x _).mp
      intro a ha
      exact le_sSup ⟨a, ha, rfl⟩
  have hpolar (x : C.Carrier) :
      upperPolar (fun a b : A ↦ b ⊓ a = ⊥) (cut x : Set A) = (cut xᶜ : Set A) := by
    ext b
    change (∀ ⦃a : A⦄, C.embedding a ≤ x → b ⊓ a = ⊥) ↔ C.embedding b ≤ xᶜ
    constructor
    · intro h
      apply le_compl_comm.mpr
      rw [← hsup x]
      apply sSup_le
      rintro _ ⟨a, ha, rfl⟩
      apply le_compl_iff_disjoint_left.mpr
      rw [disjoint_iff, ← map_inf, h ha, map_bot]
    · intro h a ha
      apply C.embedding_injective
      rw [map_inf, map_bot]
      exact le_bot_iff.mp ((inf_le_inf h ha).trans (by simp))
  let reg : C.Carrier → RegularIdeal A := fun x ↦
    ⟨cut x, by rw [hpolar, hpolar, compl_compl]⟩
  have hright (I : RegularIdeal A) :
      reg (sSup (C.embedding '' (I.val : Set A))) = I := by
    apply Subtype.ext
    apply Order.Ideal.ext
    ext a
    change C.embedding a ≤ sSup (C.embedding '' (I.val : Set A)) ↔ a ∈ I.val
    constructor
    · intro ha
      change a ∈ (I.val : Set A)
      rw [I.property]
      intro b hb
      have hs : sSup (C.embedding '' (I.val : Set A)) ≤ (C.embedding b)ᶜ := by
        apply sSup_le
        rintro _ ⟨t, ht, rfl⟩
        apply le_compl_iff_disjoint_left.mpr
        rw [disjoint_iff, ← map_inf, hb ht, map_bot]
      apply C.embedding_injective
      rw [map_inf, map_bot]
      exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp (ha.trans hs))
    · intro ha
      exact le_sSup ⟨a, ha, rfl⟩
  let e : C.Carrier ≃o RegularIdeal A :=
    { toFun := reg
      invFun := fun I ↦ sSup (C.embedding '' (I.val : Set A))
      left_inv := hsup
      right_inv := hright
      map_rel_iff' := fun {x y} ↦ horder x y }
  exact ⟨e, fun _ _ ↦ Iff.rfl⟩

end Paper
