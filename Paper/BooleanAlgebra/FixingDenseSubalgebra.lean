import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.BooleanSubalgebra
import Paper.BooleanAlgebra.OrderDensity

/-!
# Endomorphisms fixing a dense Boolean subalgebra

Source: *A Nonfree Compact Projective Condensed Abelian Group*, Lemma 6.13,
p. 40 of `literature/nonfree_tree_algebra_lecture.pdf`.

An ordinary Boolean endomorphism fixing an order-dense subalgebra pointwise is the identity.
Neither completeness of the algebra nor preservation of infinite joins is required.
-/

namespace Paper

/-- An endomorphism fixing an order-dense Boolean subalgebra pointwise is the identity.

Source: Lemma 6.13 (Fixing a dense subalgebra), p. 40 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Fix `x : C`. If `x ⊓ (h x)ᶜ` were nonzero, it would be strictly positive, so order
density would give `a ∈ A` with `⊥ < a` and `a ≤ x ⊓ (h x)ᶜ`. In particular `a ≤ x`,
and monotonicity of `h`, together with `h a = a`, gives `a ≤ h x`. Also `a ≤ (h x)ᶜ`.
Thus `a ≤ h x ⊓ (h x)ᶜ = ⊥`, contradicting `⊥ < a`. Consequently
`x ⊓ (h x)ᶜ = ⊥`, which is equivalent to `x ≤ h x` in a Boolean algebra. Apply this
inequality to `xᶜ`. Complement preservation gives `xᶜ ≤ (h x)ᶜ`, and taking complements
gives `h x ≤ x`. Antisymmetry gives `h x = x` for every `x`; extensionality identifies
`h` with the identity bounded lattice homomorphism.
-/
theorem eq_id_of_fixes_order_dense_subalgebra {C : Type*} [BooleanAlgebra C]
    (A : BooleanSubalgebra C) (hA : IsOrderDense (A : Set C))
    (h : BoundedLatticeHom C C) (hfix : ∀ a ∈ A, h a = a) :
    h = BoundedLatticeHom.id C := by
  classical
  have hle (x : C) : x ≤ h x := by
    apply disjoint_compl_right_iff.mp
    rw [disjoint_iff]
    by_contra hn
    obtain ⟨a, ha, hapos, hal⟩ := hA _ (bot_lt_iff_ne_bot.mpr hn)
    have hah : a ≤ h x := by
      calc
        a = h a := (hfix a ha).symm
        _ ≤ h x := OrderHomClass.mono h (hal.trans inf_le_left)
    exact hapos.not_ge
      ((le_inf hah (hal.trans inf_le_right)).trans (BooleanAlgebra.inf_compl_le_bot (h x)))
  ext x
  apply le_antisymm
  · have hc := hle xᶜ
    rw [map_compl' h x] at hc
    exact compl_le_compl_iff_le.mp hc
  · exact hle x

end Paper
