import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.LatticeIntervals

namespace Paper

universe u

/--
The relative Boolean algebra `B ↾ b` from Definition 2.7 of
`literature/nonfree_tree_algebra_lecture.pdf` (p. 5).  Its carrier is the
order interval `Set.Iic b`, so its elements are ambient elements `a : B`
with `a ≤ b`; the interval's bottom is ambient `0`, its top is `b`, and its
Boolean complement is computed inside the interval as `b ⊓ aᶜ`.
-/
abbrev BooleanInterval {B : Type u} [BooleanAlgebra B] (b : B) := Set.Iic b

/--
The relative Boolean algebra structure on `B ↾ b`, from Definition 2.7.
Finite meets and joins and the order are inherited from `B`; the complement
field is explicitly `a ↦ b ⊓ aᶜ`.  A `BoundedLatticeHom` out of this type
therefore preserves the relative bottom `0` and relative top `b` through the
ordinary `map_bot` and `map_top` laws.
-/
instance booleanIntervalBooleanAlgebra {B : Type u} [BooleanAlgebra B] (b : B) :
    BooleanAlgebra (BooleanInterval b) where
  __ := (inferInstance : DistribLattice (Set.Iic b))
  __ := (inferInstance : Top (Set.Iic b))
  __ := (inferInstance : Bot (Set.Iic b))
  compl := fun a => ⟨b ⊓ (a : B)ᶜ, inf_le_left⟩
  inf_compl_le_bot := by
    intro a
    apply Subtype.mk_le_mk.mpr
    change (a : B) ⊓ (b ⊓ (a : B)ᶜ) ≤ (⊥ : B)
    calc
      (a : B) ⊓ (b ⊓ (a : B)ᶜ) = ((a : B) ⊓ b) ⊓ (a : B)ᶜ := by rw [inf_assoc]
      _ ≤ (a : B) ⊓ (a : B)ᶜ := inf_le_inf_right _ inf_le_left
      _ ≤ (⊥ : B) := BooleanAlgebra.inf_compl_le_bot _
  top_le_sup_compl := by
    intro a
    apply Subtype.mk_le_mk.mpr
    change b ≤ (a : B) ⊔ (b ⊓ (a : B)ᶜ)
    calc
      b = b ⊓ ((a : B) ⊔ (a : B)ᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (b ⊓ (a : B)) ⊔ (b ⊓ (a : B)ᶜ) := by rw [inf_sup_left]
      _ ≤ (a : B) ⊔ (b ⊓ (a : B)ᶜ) := by rw [inf_eq_right.mpr a.property]
  le_top := by
    intro a
    exact a.property
  bot_le := by
    intro a
    exact bot_le

/-- The explicit ambient formula for relative complementation; source: Definition 2.7, p. 5. -/
@[simp]
theorem booleanInterval_coe_compl {B : Type u} [BooleanAlgebra B] (b : B)
    (a : BooleanInterval b) :
    ((aᶜ : BooleanInterval b) : B) = b ⊓ (a : B)ᶜ := rfl

/-- The relative top is the ambient interval bound; source: Definition 2.7, p. 5. -/
@[simp]
theorem booleanInterval_coe_top {B : Type u} [BooleanAlgebra B] (b : B) :
    ((⊤ : BooleanInterval b) : B) = b := rfl

/-- The relative bottom is the ambient bottom; source: Definition 2.7, p. 5. -/
@[simp]
theorem booleanInterval_coe_bot {B : Type u} [BooleanAlgebra B] (b : B) :
    ((⊥ : BooleanInterval b) : B) = (⊥ : B) := rfl

/-- The interval below `0` is the one-element Boolean algebra; source: Definition 2.7, p. 5. -/
instance booleanIntervalZeroSubsingleton {B : Type u} [BooleanAlgebra B] :
    Subsingleton (BooleanInterval (⊥ : B)) where
  allEq a c := by
    apply Subtype.ext
    have ha : (a : B) = (⊥ : B) := le_antisymm a.property bot_le
    have hc : (c : B) = (⊥ : B) := le_antisymm c.property bot_le
    exact ha.trans hc.symm

end Paper
