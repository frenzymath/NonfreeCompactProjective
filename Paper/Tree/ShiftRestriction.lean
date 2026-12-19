import Paper.Tree.TaggedSumData

/-!
# First-coordinate shifts commute with restrictions

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pages 26–27,
and the first verification paragraph on page 27. The shift is the literal ordinal-block
shift of the first coordinate; the restrictions are the total operations of Definition 3.3.
-/

namespace Paper.TaggedSum

universe u

/-- The first-coordinate shift commutes with every total three-choice restriction.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pages 26–27,
and the first verification paragraph on page 27.

Proof: The root is fixed by both operations. A scalar-only terminal is fixed by every
restriction before and after its scalar is shifted, so both composites give the shifted
scalar-only node. For a terminal starting with a triple, split the restriction index into
zero and a positive index. At zero, the restriction on the shifted node selects the `m`-th
entry of the shifted first triple. Restricting first selects the original `m`-th scalar,
and shifting the resulting scalar-only node gives that same translated scalar.

At a positive index that contains a triple, both composites retain the translated first
triple, the same unmodified intervening triples, and the selected original scalar at that
index, discarding the remainder. All unmodified labels are transported by `inclusion`
into the same ambient label subtype. If the index is the terminal scalar or lies beyond
it, restriction fixes both the original node and the shifted node, since shifting does
not change the number of triples.

For a branch the same split applies. At zero both composites give the shifted selected
scalar with an empty triple prefix. At a positive index both give the terminal node with
the shifted first triple, the same intervening triples, and the selected unshifted scalar.
Equality of finite prefixes follows entrywise from the explicit `List.ofFn` formula for
branch restrictions. These cases exhaust all raw nodes, all indices, and all three choices.
The argument does not use membership in a particular tree, positivity of `lam`, or a bound
on the tag, so it also applies to every node in each summand of the source construction.
-/
theorem restrict_shift (lam : Ordinal.{u}) (H : Set (Ordinal.{u})) (xi : H)
    (v : RawNode (Set.Iio lam)) (i : ℕ) (m : Fin 3) :
    (shift lam H xi v).restrict i m = shift lam H xi (v.restrict i m) := by
  cases v with
  | root => rfl
  | terminal ts a =>
      cases ts with
      | nil => simp [shift, RawNode.restrict]
      | cons t ts =>
          cases i with
          | zero => simp [shift, RawNode.restrict]
          | succ i =>
              by_cases hi : i < ts.length
              · simp [shift, RawNode.restrict, hi]
              · simp [shift, RawNode.restrict, hi]
  | branch f =>
      cases i with
      | zero => simp [shift, RawNode.restrict]
      | succ i =>
          simp [shift, RawNode.restrict, List.ofFn_succ, List.map_ofFn, Function.comp_def]

end Paper.TaggedSum
