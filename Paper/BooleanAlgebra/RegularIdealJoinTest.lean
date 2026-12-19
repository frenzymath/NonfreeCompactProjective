import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Ideal
import Mathlib.Order.Concept
import Paper.BooleanAlgebra.GeneratedRegularJoin
import Paper.BooleanAlgebra.GeneratedIdeal
import Paper.BooleanAlgebra.AnnihilatorDensity

/-!
# The positive-element test for joins of regular ideals

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 6.5, p. 37,
the paragraph beginning "For any ideal J, the test" through the family join test.

The join is specified by `IsLUB` in the existing inclusion order. Its existence and its
generated-double-annihilator formula are supplied by `RegularIdeal.exists_generated_join`.
-/

namespace Paper.BooleanAlgebra.RegularIdeal

/-- An element belongs to a join of regular ideals exactly when every positive element
below it bounds a positive member of some ideal in the family.

Source: Proposition 6.5, p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`, the
paragraph beginning "For any ideal J, the test" and its conclusion about a family join.

Proof: Put `J = idealGen (⋃ i, (I i).val)`. The generated-join theorem gives a regular ideal
whose underlying set is `Jᗮᗮ` and which is a least upper bound of `Set.range I`. Uniqueness
of least upper bounds identifies this ideal with `K`, so membership in `K` is membership
in `Jᗮᗮ`. The double-annihilator density test says that this is equivalent to every
positive `d ≤ a` bounding a positive `y ∈ J`.

For the forward implication, fix such a `d` and choose `⊥ < y ≤ d` in `J`. The generated
ideal's membership formula supplies a finite subset `F` of the union with `y ≤ F.sup id`.
Finite distributivity gives `y = y ⊓ F.sup id = F.sup (fun s ↦ y ⊓ s)`. If all these
meets were bottom, their finite join would be bottom, contradicting positivity of `y`.
Choose `s ∈ F` with `⊥ < y ⊓ s`, and choose `i` with `s ∈ (I i).val`, using that `F`
is contained in the union. The element `x = y ⊓ s` belongs to `(I i).val` by downward
closure and satisfies `⊥ < x` and `x ≤ y ≤ d`, as required. In particular the finite
witness cannot be empty in this positive case; no nonempty-witness hypothesis is added.

Conversely, for every positive `d ≤ a` the assumed condition supplies `i` and a positive
`x ∈ (I i).val` with `x ≤ d`. This `x` is in the union and hence in its generated ideal
`J`. The double-annihilator density test gives `a ∈ Jᗮᗮ`, and therefore `a ∈ K.val`.

For an empty index sort the condition holds exactly when `a = ⊥`: if `a` is positive,
take `d = a`, and there can be no index witness. When `a = ⊥` there is no positive `d`
below it. Thus both the empty join and the trivial Boolean algebra are included.
-/
theorem mem_isLUB_iff {A : Type*} [BooleanAlgebra A] {ι : Sort*}
    (I : ι → RegularIdeal A) (K : RegularIdeal A) (hK : IsLUB (Set.range I) K) (a : A) :
    a ∈ K.val ↔
      ∀ d : A, ⊥ < d → d ≤ a →
        ∃ i : ι, ∃ x ∈ (I i).val, ⊥ < x ∧ x ≤ d := by
  classical
  let S : Set A := ⋃ i, ((I i).val : Set A)
  let J : Order.Ideal A := idealGen S
  obtain ⟨K₀, hK₀val, hK₀lub⟩ := exists_generated_join I
  have hEq : K = K₀ := hK.unique hK₀lub
  constructor
  · intro ha d hd hda
    have ha₀ : a ∈ upperPolar (fun x b : A ↦ b ⊓ x = ⊥)
        (upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (J : Set A)) := by
      have haK₀ : a ∈ (K₀.val : Set A) := by
        rw [← hEq]
        exact ha
      rw [hK₀val] at haK₀
      exact haK₀
    obtain ⟨y, hyJ, hypos, hyd⟩ :=
      (annihilator_density_test J a).1.mp ha₀ d hd hda
    obtain ⟨F, hFS, hyF⟩ := (idealGen_spec S).1 y |>.mp hyJ
    have hsome : ∃ s ∈ F, ⊥ < y ⊓ s := by
      by_contra hnone
      have hall : ∀ s ∈ F, y ⊓ s = ⊥ := by
        intro s hs
        by_contra hne
        exact hnone ⟨s, hs, bot_lt_iff_ne_bot.mpr hne⟩
      apply hypos.ne'
      calc
        y = y ⊓ F.sup id := (inf_eq_left.mpr hyF).symm
        _ = F.sup (fun s ↦ y ⊓ s) := Finset.sup_inf_distrib_left F id y
        _ = ⊥ := by simpa only [Finset.sup_eq_bot_iff] using hall
    obtain ⟨s, hsF, hys⟩ := hsome
    obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp (hFS hsF)
    refine ⟨i, y ⊓ s, (I i).val.lower inf_le_right hsi, hys, ?_⟩
    exact inf_le_left.trans hyd
  · intro h
    have ha₀ : a ∈ upperPolar (fun x b : A ↦ b ⊓ x = ⊥)
        (upperPolar (fun x b : A ↦ b ⊓ x = ⊥) (J : Set A)) :=
      (annihilator_density_test J a).1.mpr (by
        intro d hd hda
        obtain ⟨i, x, hxi, hxpos, hxd⟩ := h d hd hda
        exact ⟨x, (idealGen_spec S).2.1 (Set.mem_iUnion.mpr ⟨i, hxi⟩), hxpos, hxd⟩)
    have haK₀ : a ∈ (K₀.val : Set A) := by
      rw [hK₀val]
      exact ha₀
    rw [hEq]
    exact haK₀

end Paper.BooleanAlgebra.RegularIdeal
