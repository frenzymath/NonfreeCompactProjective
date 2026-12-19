import Paper.BooleanAlgebra.RegularIdeal

/-!
# Principal regular ideals

Source: Proposition 6.5, p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`,
the paragraph identifying the original algebra with its principal ideals.
-/

namespace Paper.BooleanAlgebra.RegularIdeal

/-- The annihilator of a principal ideal is the principal ideal of the complement.
Source: Proposition 6.5, p. 37. Disjointness from everything below `a` is equivalent to
disjointness from `a`, hence to lying below its complement. -/
theorem annihilator_principal {A : Type*} [BooleanAlgebra A] (a : A) :
    upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (Order.Ideal.principal a : Set A) =
      (Order.Ideal.principal aᶜ : Set A) := by
  ext b
  change (∀ ⦃x : A⦄, x ≤ a → b ⊓ x = ⊥) ↔ b ≤ aᶜ
  rw [le_compl_iff_disjoint_right, disjoint_iff]
  constructor
  · intro h
    exact h le_rfl
  · intro h x hx
    exact le_bot_iff.mp ((inf_le_inf_left b hx).trans h.le)

/-- The principal ideal as a regular ideal (Proposition 6.5, p. 37).
The preceding annihilator calculation applied twice proves regularity. -/
def principal {A : Type*} [BooleanAlgebra A] (a : A) : RegularIdeal A :=
  ⟨Order.Ideal.principal a, by
    rw [annihilator_principal, annihilator_principal, compl_compl]⟩

/-- Principal regular ideals distinguish their generators (Proposition 6.5, p. 37).
Each generator belongs to its principal ideal, so equality gives both inequalities. -/
theorem principal_injective {A : Type*} [BooleanAlgebra A] :
    Function.Injective (principal : A → RegularIdeal A) := by
  intro a b h
  have hval := congrArg Subtype.val h
  change Order.Ideal.principal a = Order.Ideal.principal b at hval
  apply le_antisymm
  · change a ∈ Order.Ideal.principal b
    rw [← hval]
    exact le_rfl
  · change b ∈ Order.Ideal.principal a
    rw [hval]
    exact le_rfl

end Paper.BooleanAlgebra.RegularIdeal
