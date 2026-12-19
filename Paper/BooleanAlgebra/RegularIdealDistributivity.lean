import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Ideal
import Paper.BooleanAlgebra.RegularIdealCompleteLattice
import Paper.BooleanAlgebra.RegularIdealJoinTest
import Paper.BooleanAlgebra.RegularIdealIntersections

/-!
# Meet with a regular ideal distributes over arbitrary joins

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 6.5, p. 37,
the paragraph beginning "Suppose a" and ending with the two finite distributive laws.

The complete lattice is supplied explicitly with its order identified as ideal inclusion.
All operations in the distribution equation are taken from that complete lattice.
-/

namespace Paper.BooleanAlgebra.RegularIdeal

/-- Meet with a fixed regular ideal distributes over every indexed join in the inclusion order.

Source: Proposition 6.5, p. 37 of `literature/nonfree_tree_algebra_lecture.pdf`, the
paragraph proving `I ∩ (⋁ j, I j) = ⋁ j, I ∩ I j` by the positive-element join test.

Proof: The regular-ideal intersection theorem supplies, for any two regular ideals, a
regular ideal whose underlying set is their intersection and which is their greatest lower
bound in the inherited inclusion order. The given `L` has that same partial order by `hL`,
so uniqueness of greatest lower bounds identifies each binary meet in `L` with this
intersection. The indexed joins in `L` likewise have the least-upper-bound property in the
inherited order, which is exactly the hypothesis of the positive-element join test.

Each `I ⊓ F j` is below `I` and below `F j`, hence below `I ⊓ (⨆ j, F j)`. The
least-upper-bound property therefore gives
`(⨆ j, I ⊓ F j) ≤ I ⊓ (⨆ j, F j)`.

For the other inclusion take `a` in the underlying intersection of `I` with `⨆ j, F j`.
For every `⊥ < d ≤ a`, the join test supplies an index `j` and a positive `x ∈ (F j).val`
with `x ≤ d`. Since `x ≤ d ≤ a` and `a ∈ I.val`, downward closure puts `x` in `I.val`
as well. Thus `x` is a positive member of the underlying intersection of `I` and `F j`
below `d`. Applying the join test to the family `fun j ↦ I ⊓ F j` gives membership of
`a` in its join. Inclusion in both directions and extensionality give the equality.

The inherited-order comparison handles empty and singleton families uniformly; in an
empty family the join test forces the only possible member to be bottom. No step requires
a positive element of `A`; the one-element Boolean algebra is included too.
The two-member instance gives binary meet-over-join distribution. Distributing meet
twice then gives `(a ⊔ b) ⊓ (a ⊔ c) = a ⊔ (b ⊓ c)`, the other finite distributive law.
-/
theorem inf_iSup_eq {A : Type*} [BooleanAlgebra A]
    (L : CompleteLattice (RegularIdeal A))
    (hL : L.toPartialOrder = RegularIdeal.instPartialOrder (A := A))
    {ι : Sort*} (I : RegularIdeal A) (F : ι → RegularIdeal A) :
    let _ : CompleteLattice (RegularIdeal A) := L
    I ⊓ (⨆ j, F j) = ⨆ j, I ⊓ F j := by
  let _ : CompleteLattice (RegularIdeal A) := L
  have to_inherited {x y : RegularIdeal A}
      (h : @LE.le _ L.toPartialOrder.toPreorder.toLE x y) :
      @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE x y := by
    rw [hL] at h
    exact h
  have from_inherited {x y : RegularIdeal A}
      (h : @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE x y) :
      @LE.le _ L.toPartialOrder.toPreorder.toLE x y := by
    rw [hL]
    exact h
  have inf_val_eq (X Y : RegularIdeal A) :
      ((X ⊓ Y).val : Set A) = (X.val : Set A) ∩ (Y.val : Set A) := by
    obtain ⟨K, hKset, hKglb⟩ :=
      Paper.BooleanAlgebra.exists_regularIdeal_iInter
        (I := fun b : Bool => if b then X else Y)
    have hKX : @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE K X := by
      have hh := (hKglb K).mp
        (@le_refl _ (RegularIdeal.instPartialOrder (A := A)).toPreorder K)
      simpa using hh true
    have hKY : @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE K Y := by
      have hh := (hKglb K).mp
        (@le_refl _ (RegularIdeal.instPartialOrder (A := A)).toPreorder K)
      simpa using hh false
    have hXK : @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE
        (X ⊓ Y) K := by
      apply (hKglb (X ⊓ Y)).mpr
      intro b
      cases b
      · exact to_inherited inf_le_right
      · exact to_inherited inf_le_left
    have heq : X ⊓ Y = K := by
      apply @PartialOrder.le_antisymm _ L.toPartialOrder
      · exact from_inherited hXK
      · exact @SemilatticeInf.le_inf _ L.toSemilatticeInf K X Y
          (from_inherited hKX) (from_inherited hKY)
    rw [heq, hKset]
    ext a
    constructor
    · intro ha
      have hh := Set.mem_iInter.mp ha
      exact ⟨by simpa using hh true, by simpa using hh false⟩
    · rintro ⟨haX, haY⟩
      apply Set.mem_iInter.mpr
      intro b
      cases b <;> simp [haX, haY]

  have hsupL : @IsLUB _ L.toPartialOrder.toPreorder.toLE
      (Set.range F) (⨆ j, F j) := by
    exact @isLUB_iSup _ ι L F
  have hsup : IsLUB (Set.range F) (⨆ j, F j) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact to_inherited (hsupL.1 ⟨j, rfl⟩)
    · intro a ha
      have haL : @upperBounds _ L.toPartialOrder.toPreorder.toLE (Set.range F) a := by
        intro z hz
        exact from_inherited (ha hz)
      exact to_inherited (hsupL.2 haL)
  have hsupL' : @IsLUB _ L.toPartialOrder.toPreorder.toLE
      (Set.range (fun j => I ⊓ F j)) (⨆ j, I ⊓ F j) := by
    exact @isLUB_iSup _ ι L (fun j => I ⊓ F j)
  have hsup' : IsLUB (Set.range (fun j => I ⊓ F j)) (⨆ j, I ⊓ F j) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact to_inherited (hsupL'.1 ⟨j, rfl⟩)
    · intro a ha
      have haL : @upperBounds _ L.toPartialOrder.toPreorder.toLE
          (Set.range (fun j => I ⊓ F j)) a := by
        intro z hz
        exact from_inherited (ha hz)
      exact to_inherited (hsupL'.2 haL)
  apply Subtype.ext
  apply SetLike.ext'
  ext a
  constructor
  · intro ha
    have haI : a ∈ I.val := by
      have hh : @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE
          (I ⊓ (⨆ j, F j)) I := to_inherited inf_le_left
      exact hh ha
    have haJ : a ∈ (⨆ j, F j).val := by
      have hh : @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE
          (I ⊓ (⨆ j, F j)) (⨆ j, F j) := to_inherited inf_le_right
      exact hh ha
    apply (mem_isLUB_iff (fun j => I ⊓ F j) (⨆ j, I ⊓ F j) hsup' a).mpr
    intro d hd hda
    obtain ⟨j, x, hxF, hxp, hxd⟩ :=
      (mem_isLUB_iff F (⨆ j, F j) hsup a).mp haJ d hd hda
    refine ⟨j, x, ?_, hxp, hxd⟩
    change x ∈ ((I ⊓ F j).val : Set A)
    rw [inf_val_eq]
    exact ⟨I.val.lower (hxd.trans hda) haI, hxF⟩
  · intro ha
    have hle : @LE.le _ (RegularIdeal.instPartialOrder (A := A)).toPreorder.toLE
        (⨆ j, I ⊓ F j) (I ⊓ (⨆ j, F j)) := by
      apply hsup'.2
      rintro _ ⟨j, rfl⟩
      have hfj : @LE.le _ L.toSemilatticeInf.toPartialOrder.toPreorder.toLE
          (@SemilatticeInf.inf _ L.toSemilatticeInf I (F j)) (⨆ j, F j) := by
        exact @Preorder.le_trans _ L.toSemilatticeInf.toPartialOrder.toPreorder
          (@SemilatticeInf.inf _ L.toSemilatticeInf I (F j)) (F j) (⨆ j, F j)
          (@SemilatticeInf.inf_le_right _ L.toSemilatticeInf I (F j))
          (@le_iSup _ ι L F j)
      exact to_inherited (@SemilatticeInf.le_inf _ L.toSemilatticeInf
        (@SemilatticeInf.inf _ L.toSemilatticeInf I (F j)) I (⨆ j, F j)
        (@SemilatticeInf.inf_le_left _ L.toSemilatticeInf I (F j)) hfj)
    exact hle ha


end Paper.BooleanAlgebra.RegularIdeal
