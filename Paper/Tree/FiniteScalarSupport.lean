import Paper.Tree.TaggedSumSupport
import Mathlib.Data.Fintype.Order

/-!
# Finiteness of finite-node scalar support

The scalar support of a terminal raw node is finite because it contains its final
scalar and the three coordinates of each member of a finite triple list.
-/

noncomputable section

universe u

namespace Paper

/-- The scalar support of every finite terminal raw node is finite.

This is the finite-support fact used by the endpoint exhaustion argument for the
stationary tagged sum. It is independent of tree membership and of the label set.
-/
theorem RawNode.terminal_scalarSupport_finite
    {L : Set (Ordinal.{u})}
    (ts : List (Triple L)) (a : Scalar L) :
    (RawNode.terminal ts a).scalarSupport.Finite := by
  have finite_triple_support (t : Triple L) :
      {x : Ordinal.{u} | ∃ m : Fin 3, (t m).val = x}.Finite := by
    simpa only [Set.range, exists_eq_left'] using
      (Set.finite_range (fun m : Fin 3 => ((t m).val)))
  have hts :
      {x : Ordinal.{u} | ∃ t ∈ ts, ∃ m : Fin 3, (t m).val = x}.Finite := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
        have ht := finite_triple_support t
        have hsplit :
            {x : Ordinal.{u} | ∃ t' ∈ t :: ts, ∃ m : Fin 3, (t' m).val = x} =
              {x : Ordinal.{u} | ∃ m : Fin 3, (t m).val = x} ∪
              {x : Ordinal.{u} | ∃ t' ∈ ts, ∃ m : Fin 3, (t' m).val = x} := by
          ext x
          constructor
          · rintro ⟨t', ⟨htmem, hm⟩⟩
            rcases List.mem_cons.mp htmem with rfl | hts'
            · exact Or.inl hm
            · exact Or.inr ⟨t', hts', hm⟩
          · intro hx
            rcases hx with hm | ⟨t', hts', hm⟩
            · exact ⟨t, ⟨List.mem_cons.mpr (Or.inl rfl), hm⟩⟩
            · exact ⟨t', ⟨List.mem_cons.mpr (Or.inr hts'), hm⟩⟩
        rw [hsplit]
        exact ht.union ih
  have hfin := Set.Finite.insert (a.val) hts
  simpa [RawNode.scalarSupport] using hfin

end Paper
