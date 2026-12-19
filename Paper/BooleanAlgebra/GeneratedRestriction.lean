import Mathlib.Order.BooleanSubalgebra
import Paper.BooleanAlgebra.Interval

/-!
# Restricting generated Boolean algebras to an old piece

Source: Proposition 7.3, p. 45, "The dense algebras", in
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- If the restrictions of the generators belong to a subalgebra, so do all restrictions.

Source: Proposition 7.3, p. 45 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Induct on Boolean generation. Restriction takes bottom to bottom and
preserves joins. Restricting the complement of `g` gives the relative complement
of the restriction of `g` inside the old piece `a`, namely `a ∧ ¬(a ∧ f(g))`.
The target subalgebra contains `a` and is closed under these operations.
-/
theorem inf_hom_mem_of_generates {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (D : BooleanSubalgebra B) {b a : B} (hab : a ≤ b)
    (f : BoundedLatticeHom A (BooleanInterval b)) (ha : a ∈ D)
    (s : Set A) (hs : BooleanSubalgebra.closure s = ⊤)
    (hmem : ∀ g ∈ s, a ⊓ (f g).val ∈ D) (g : A) : a ⊓ (f g).val ∈ D := by
  have hcompl (x : A) : a ⊓ (f xᶜ).val = a ⊓ (a ⊓ (f x).val)ᶜ := by
    rw [map_compl']
    change a ⊓ (b ⊓ (f x).valᶜ) = a ⊓ (a ⊓ (f x).val)ᶜ
    simp only [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq,
      ← inf_assoc, inf_eq_left.mpr hab]
  have hg : g ∈ BooleanSubalgebra.closure s := by rw [hs]; exact BooleanSubalgebra.mem_top
  induction hg using BooleanSubalgebra.closure_bot_sup_induction with
  | mem x hx => exact hmem x hx
  | bot => simpa only [map_bot, booleanInterval_coe_bot, inf_bot_eq] using D.bot_mem
  | sup x hx y hy ihx ihy =>
      rw [map_sup]
      change a ⊓ ((f x).val ⊔ (f y).val) ∈ D
      rw [inf_sup_left]
      exact D.sup_mem ihx ihy
  | compl x hx ih =>
      rw [hcompl]
      exact D.inf_mem ha (D.compl_mem ih)

end Paper
