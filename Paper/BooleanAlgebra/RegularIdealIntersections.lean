import Paper.BooleanAlgebra.RegularIdeal
import Mathlib.Order.Ideal

/-!
# Intersections of regular ideals

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 6.5, paragraph
beginning “The intersection of any collection of fixed ideals is fixed”, p. 37.
-/

namespace Paper.BooleanAlgebra

/-- Intersections of double-annihilator-fixed ideals are again fixed and give greatest
lower bounds under inclusion.

Source: Proposition 6.5, p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Intersections of order ideals are order ideals because bottom membership, downward
closure, and finite-join closure hold pointwise. Let `K` be the intersection. Extensivity
of double annihilation gives `K ⊆ Kᗮᗮ`. If `K ⊆ I j`, antitonicity of annihilation applied
twice gives `Kᗮᗮ ⊆ (I j)ᗮᗮ = I j` for every `j`; hence, for a nonempty family,
`Kᗮᗮ ⊆ K`, so `K` is fixed. For the empty family, the intersection is `A`, whose
annihilator is `{⊥}` and whose double annihilator is `A`, so it is fixed directly.
Every lower bound is contained in `K` by the definition of intersection, and `K` is below
every member. Thus `K` is the greatest lower bound. The indexed intersection over an
empty type is `Set.univ`, hence the empty meet is the improper ideal `A`.
-/
theorem exists_regularIdeal_iInter {A : Type*} [BooleanAlgebra A] {ι : Type*}
    (I : ι → RegularIdeal A) :
    ∃ K : RegularIdeal A,
      ((K.val : Order.Ideal A) : Set A) = ⋂ j, ((I j).val : Set A) ∧
      ∀ L : RegularIdeal A, (L ≤ K ↔ ∀ j, L ≤ I j) := by
  let K : Order.Ideal A := ⨅ j, (I j).val
  have hK : (K : Set A) = ⋂ j, ((I j).val : Set A) := by
    simp [K, iInf, Order.Ideal.coe_sInf]
  have hfixed : (K : Set A) =
      upperPolar (fun x a : A ↦ a ⊓ x = ⊥)
        (upperPolar (fun x a : A ↦ a ⊓ x = ⊥) (K : Set A)) := by
    apply Set.Subset.antisymm
    · intro a ha b hb
      simpa only [inf_comm] using hb ha
    · intro a ha
      rw [hK]
      refine Set.mem_iInter.mpr fun j ↦ ?_
      rw [(I j).property]
      have hle : (K : Set A) ⊆ ((I j).val : Set A) :=
        iInf_le (fun j ↦ (I j).val) j
      exact upperPolar_anti _ (upperPolar_anti _ hle) ha
  refine ⟨⟨K, hfixed⟩, hK, fun L ↦ ?_⟩
  change L.val ≤ (⨅ j, (I j).val) ↔ ∀ j, L.val ≤ (I j).val
  exact le_iInf_iff

end Paper.BooleanAlgebra
