import Paper.BooleanAlgebra.Knaster
import Mathlib.Order.Hom.BoundedLattice

/-!
# Transporting the Knaster property to a smaller universe

Source: the harmless carrier resizing in the proof of Proposition 7.22, p. 57 of
`literature/nonfree_tree_algebra_lecture.pdf`. This is an elementary order-isomorphism
argument; the proof is written out here to account for the universes of index types.
-/

universe u v

namespace Paper

/-- The Knaster property descends along a Boolean order isomorphism to a carrier in a
possibly smaller universe.

Source: the carrier identification implicit in Proposition 7.22, p. 57 of
`literature/nonfree_tree_algebra_lecture.pdf`; elementary proof supplied here.

Proof: lift an uncountable index type to the universe of the source algebra and pull
its nonzero elements back along the isomorphism. Apply the source Knaster property.
Project the chosen index set along `ULift.down`. This projection is injective, so its
image remains uncountable. Preservation of meet and bottom gives pairwise compatibility
in the target. Repeated family values and the trivial Boolean algebra are allowed.
-/
theorem IsKnaster.of_orderIso {B : Type (max u v)} {C : Type u}
    [BooleanAlgebra B] [BooleanAlgebra C] (hB : IsKnaster B) (e : B ≃o C) :
    IsKnaster C := by
  intro ι hι b hb
  have hι' : ¬ Countable (ULift.{v} ι) := by
    intro h
    let := h
    exact hι (Function.Injective.countable ULift.up_injective)
  obtain ⟨s, hs, hp⟩ := hB (ULift.{v} ι) hι'
    (fun i ↦ e.symm (b i.down)) (fun i h ↦ hb i.down (by
      simpa only [e.apply_symm_apply, map_bot] using congrArg e h))
  refine ⟨ULift.down '' s, ?_, ?_⟩
  · intro h
    exact hs (Set.countable_of_injective_of_countable_image
      ULift.down_injective.injOn h)
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij hzero
    apply hp hi hj (fun h ↦ hij (congrArg ULift.down h))
    simpa only [map_inf, map_bot] using congrArg e.symm hzero

end Paper
