import Paper.BooleanAlgebra.DirectProduct
import Paper.BooleanAlgebra.Interval

/-!
# Splitting a Boolean interval over disjoint pieces

Source: the paragraph following Definition 2.7 in
`literature/nonfree_tree_algebra_lecture.pdf`, Section 2.2, page 5.

For disjoint `b` and `d`, the relative algebra below `b ∨ d` is the product of
the relative algebras below `b` and `d`.  A Boolean-algebra isomorphism is
represented here by an `OrderIso`: in Boolean algebras an order isomorphism
preserves bottom, top, finite meets and joins, and complements (the complement
is the unique Boolean complement).
-/

namespace Paper.BooleanAlgebra

open Paper

/--
The coordinate decomposition of an interval over disjoint pieces.

If `b ⊓ d = 0`, there is an order (equivalently Boolean) isomorphism from the
relative interval below `b ∨ d` to the product of the relative intervals below
`b` and `d`.  The forward map is restriction to the two pieces, and the inverse
joins the two coordinates.  The displayed subtype witnesses make the relative
units explicit.

Proof source: the paragraph after Definition 2.7 in
`literature/nonfree_tree_algebra_lecture.pdf`, Section 2.2, page 5.  For the
forward map, distributivity and the interval complement formula show that all
Boolean operations are preserved.  For the inverse, disjointness gives
`(y ∨ z) ⊓ b = y` and `(y ∨ z) ⊓ d = z`; conversely
`(x ⊓ b) ∨ (x ⊓ d) = x ⊓ (b ∨ d) = x` for `x ≤ b ∨ d`.
-/
theorem interval_split {B : Type*} [BooleanAlgebra B] (b d : B)
    (hbd : b ⊓ d = (⊥ : B)) :
    ∃ e : BooleanInterval (b ⊔ d) ≃o BooleanInterval b × BooleanInterval d,
      (∀ x : BooleanInterval (b ⊔ d),
        e x =
          (⟨(x : B) ⊓ b, inf_le_right⟩,
            ⟨(x : B) ⊓ d, inf_le_right⟩)) ∧
      (∀ y : BooleanInterval b, ∀ z : BooleanInterval d,
        e.symm (y, z) =
          ⟨(y : B) ⊔ (z : B), sup_le_sup y.property z.property⟩) := by
  let f : BooleanInterval (b ⊔ d) →
      BooleanInterval b × BooleanInterval d := fun x =>
    (⟨(x : B) ⊓ b, inf_le_right⟩,
      ⟨(x : B) ⊓ d, inf_le_right⟩)
  let g : BooleanInterval b × BooleanInterval d →
      BooleanInterval (b ⊔ d) := fun yz =>
    ⟨(yz.1 : B) ⊔ (yz.2 : B), sup_le_sup yz.1.property yz.2.property⟩
  have h_y_d : ∀ y : BooleanInterval b, (y : B) ⊓ d = (⊥ : B) := by
    intro y
    apply le_antisymm
    · calc
        (y : B) ⊓ d ≤ b ⊓ d := inf_le_inf_right d y.property
        _ = ⊥ := hbd
    · exact bot_le
  have h_z_b : ∀ z : BooleanInterval d, (z : B) ⊓ b = (⊥ : B) := by
    intro z
    apply le_antisymm
    · calc
        (z : B) ⊓ b ≤ d ⊓ b := inf_le_inf_right b z.property
        _ = b ⊓ d := inf_comm d b
        _ = ⊥ := hbd
    · exact bot_le
  have h_left : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    change ((x : B) ⊓ b) ⊔ ((x : B) ⊓ d) = (x : B)
    rw [← inf_sup_left, inf_eq_left.mpr x.property]
  have h_right : Function.RightInverse g f := by
    intro yz
    apply Prod.ext
    · apply Subtype.ext
      change ((yz.1 : B) ⊔ (yz.2 : B)) ⊓ b = (yz.1 : B)
      rw [inf_sup_right, h_z_b yz.2, sup_bot_eq, inf_eq_left.mpr yz.1.property]
    · apply Subtype.ext
      change ((yz.1 : B) ⊔ (yz.2 : B)) ⊓ d = (yz.2 : B)
      rw [inf_sup_right, h_y_d yz.1, bot_sup_eq, inf_eq_left.mpr yz.2.property]
  have h_f_mono : Monotone f := by
    intro x x' hxx'
    change (x : B) ≤ (x' : B) at hxx'
    constructor
    · change (x : B) ⊓ b ≤ (x' : B) ⊓ b
      exact inf_le_inf_right b hxx'
    · change (x : B) ⊓ d ≤ (x' : B) ⊓ d
      exact inf_le_inf_right d hxx'
  have h_g_mono : Monotone g := by
    intro yz yz' hyz
    change ((yz.1 : B) ⊔ (yz.2 : B)) ≤
      ((yz'.1 : B) ⊔ (yz'.2 : B))
    apply sup_le_sup
    · exact_mod_cast hyz.1
    · exact_mod_cast hyz.2
  let e0 : BooleanInterval (b ⊔ d) ≃
      BooleanInterval b × BooleanInterval d :=
    { toFun := f
      invFun := g
      left_inv := h_left
      right_inv := h_right }
  let e : BooleanInterval (b ⊔ d) ≃o
      BooleanInterval b × BooleanInterval d :=
    e0.toOrderIso h_f_mono h_g_mono
  refine ⟨e, ?_, ?_⟩
  · intro x
    rfl
  · intro y z
    rfl

end Paper.BooleanAlgebra
