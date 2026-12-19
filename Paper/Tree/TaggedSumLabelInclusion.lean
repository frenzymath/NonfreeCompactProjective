import Paper.Tree.TaggedSumData
import Paper.Tree.LabelEmbedding

/-! # Coordinate inclusion between nested tagged label sets

Source: Definition 4.11, pp. 26–27, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.TaggedSum

universe u

/-- Nested tag sets induce the literal inclusion of their ambient scalar labels. -/
def labelsInclusion (lam : Ordinal.{u}) {H K : Set (Ordinal.{u})} (h : H ⊆ K) :
    Scalar (labels lam H) ↪o Scalar (labels lam K) where
  toFun a := ⟨a.val, by
    rcases a.property with ha | ⟨xi, hxi, b, hb, hab⟩
    · exact Or.inl ha
    · exact Or.inr ⟨xi, h hxi, b, hb, hab⟩⟩
  inj' := fun _ _ hab ↦ Subtype.ext (congrArg (fun a : Scalar (labels lam K) ↦ a.val) hab)
  map_rel_iff' := Iff.rfl

/-- Enlarging the tag set commutes with the literal first-coordinate shift.

Source: Definition 4.11, pp. 26–27. The scalar-only case translates the same
ordinal; the other terminal case translates the same first triple and retains
all later ordinals. At a branch apply the same check separately at zero and
at positive coordinates. All subtype membership witnesses are irrelevant.
-/
theorem mapLabels_shift (lam : Ordinal.{u}) {H K : Set (Ordinal.{u})}
    (h : H ⊆ K) (xi : H) (a : RawNode (Set.Iio lam)) :
    (shift lam H xi a).mapLabels (labelsInclusion lam h) =
      shift lam K ⟨xi.val, h xi.property⟩ a := by
  cases a with
  | root => rfl
  | terminal ts a =>
      cases ts with
      | nil => rfl
      | cons t ts =>
          simp only [shift, RawNode.mapLabels, List.map_cons, List.map_map]
          rfl
  | branch ts =>
      apply congrArg RawNode.branch
      funext i
      by_cases hi : i = 0 <;>
        simp only [hi, ite_true, ite_false] <;> rfl

end Paper.TaggedSum
