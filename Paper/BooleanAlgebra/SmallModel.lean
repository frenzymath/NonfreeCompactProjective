import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.SetTheory.Ordinal.Univ

/-!
# A small carrier for a cardinal-bounded Boolean algebra

Source: the carrier resizing implicit in Proposition 7.22, p. 57 of
`literature/nonfree_tree_algebra_lecture.pdf`. This uses Mathlib's existing `Small`
and `Shrink` constructions and transports the entire Boolean structure.
-/

universe u v

namespace Paper

/-- A Boolean algebra whose cardinal is bounded by the lift of a small cardinal has
an order-isomorphic Boolean algebra in that smaller universe, with the same size bound.

Source: carrier resizing for Proposition 7.22, p. 57 of
`literature/nonfree_tree_algebra_lecture.pdf`; elementary universe bookkeeping.

Proof: the cardinal inequality makes the source type small by Mathlib's smallness
criterion. Take its `Shrink`, and transport the Boolean algebra along the inverse of
`equivShrink`. This equivalence is an order isomorphism by the transported order.
The cardinal of the shrink, lifted back, equals that of the original carrier, so
reflection of inequalities by cardinal lift gives the required small size bound.
This works for finite and singleton Boolean algebras as well.
-/
theorem exists_small_booleanAlgebra_orderIso {B : Type v} [BooleanAlgebra B]
    {κ : Cardinal.{u}} (hB : Cardinal.lift.{u} (Cardinal.mk B) ≤ Cardinal.lift.{v} κ) :
    ∃ (C : Type u) (_ : BooleanAlgebra C), ∃ _e : B ≃o C, Cardinal.mk C ≤ κ := by
  let : Small.{u} B := Cardinal.small_of_lift_mk_le_lift hB
  let C := Shrink.{u} B
  let e : B ≃ C := equivShrink B
  let : BooleanAlgebra C := e.symm.booleanAlgebra
  let eo : B ≃o C :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b
        simp only [e.symm_apply_apply] }
  refine ⟨C, inferInstance, eo, ?_⟩
  apply Cardinal.lift_le.{v}.mp
  simpa only [C, Cardinal.lift_mk_shrink'] using hB

end Paper
