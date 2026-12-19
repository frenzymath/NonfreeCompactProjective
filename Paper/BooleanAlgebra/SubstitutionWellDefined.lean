import Paper.BooleanAlgebra.CoordinateSemantics
import Paper.BooleanAlgebra.TermHomCompatibility
import Paper.BooleanAlgebra.TwoValuedSeparation

/-!
# Well-defined substitution in the coordinate presentation

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the concrete construction
following Definition 2.15, p. 8, beginning "To see that substitution into D is well defined".

Two finite terms defining the same subset of the satisfying two-valued assignments
have equal values under every satisfying assignment into any Boolean algebra.
The coordinate space and its generators are the existing `BooleanSatisfyingAssignment`
and `booleanCoordinate` from `Paper.BooleanAlgebra.CoordinateSemantics`.
-/

universe u v

namespace Paper

/-- Equal coordinate term subsets have equal values under every satisfying assignment.

Source: the concrete construction after Definition 2.15, p. 8 of
`literature/nonfree_tree_algebra_lecture.pdf`, in the paragraph proving that substitution
into an arbitrary Boolean algebra is well defined.

Proof: suppose the two values in `D` are distinct. Two-valued separation supplies a
Boolean homomorphism `f : D → Bool` taking them to different values. Put `a s = f (d s)`.
Structural induction on terms shows that applying `f` to a term value at `d` equals
evaluating that term at `a`, since `f` preserves bottom, top, meet, join and complement.
For each equation in `R`, apply `f` to the equality supplied by `hd` and use this
compatibility on both sides. Thus `a` satisfies all of `R` and determines a point of
`BooleanSatisfyingAssignment R`.

The two term values at this point are different elements of `Bool`, so exactly one
is `true`. By coordinate semantics the point belongs to exactly one of the coordinate
term subsets, contradicting `hcoord`. Therefore the original values in `D` are equal.
No nontriviality or consistency assumption is needed: if `D` is trivial the conclusion
already holds, and if the coordinate space is empty the supposed unequal values would
construct a point in that empty space.
-/
theorem BooleanTerm.eval_eq_of_coordinate_eq {S : Type u} {D : Type v} [BooleanAlgebra D]
    (R : Set (BooleanEquation S)) (t₁ t₂ : BooleanTerm S)
    (hcoord : t₁.eval (booleanCoordinate R) = t₂.eval (booleanCoordinate R))
    (d : S → D) (hd : SatisfiesBooleanRelations R d) :
    t₁.eval d = t₂.eval d := by
  by_contra hne
  obtain ⟨f, hf⟩ := existsTwoValuedHomSeparating D hne
  let a : BooleanSatisfyingAssignment R := ⟨fun s ↦ f (d s), by
    intro e he
    change e.lhs.eval (fun s ↦ f (d s)) = e.rhs.eval (fun s ↦ f (d s))
    rw [← e.lhs.eval_hom f d, ← e.rhs.eval_hom f d]
    exact congrArg f (hd e he)⟩
  rw [t₁.eval_booleanCoordinate R, t₂.eval_booleanCoordinate R] at hcoord
  have ha : (t₁.eval a.val = true) ↔ (t₂.eval a.val = true) := Set.ext_iff.mp hcoord a
  have hval : t₁.eval a.val = t₂.eval a.val := Bool.eq_iff_iff.mpr ha
  exact hf ((t₁.eval_hom f d).trans (hval.trans (t₂.eval_hom f d).symm))

end Paper
