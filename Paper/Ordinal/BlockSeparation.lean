import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Separation of the ordinal blocks in a tagged sum

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pages 26–27.
The first-coordinate shift is `a ↦ lam * xi + a`, using ordinal multiplication and addition.
Blocks are ordered by their tags, and each block is an order-preserving copy of `lam`.
-/

namespace Paper

universe u

/-- The ordinal blocks in Definition 4.11 are strictly ordered by their tags, and the shift
inside each block is strictly increasing and injective on the ordinals below its length.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pages 26–27,
especially the description of a block as a copy of `lam` following `xi` earlier blocks.

Proof: If `xi < xi'` and `a < lam`, strict increase of ordinal addition in its right
argument gives `lam * xi + a < lam * xi + lam = lam * (xi + 1)`.
The tag inequality gives `xi + 1 ≤ xi'`, so monotonicity of multiplication in its right
argument gives `lam * (xi + 1) ≤ lam * xi'`. Since `0 ≤ a'`, we also have
`lam * xi' ≤ lam * xi' + a'`. Composing these inequalities proves strict separation.
For fixed `xi`, if `a < a'`, the same strict increase of addition in the right argument
gives `lam * xi + a < lam * xi + a'`. Restricting this to `a, a' < lam` gives the
claimed strict monotonicity. If two arguments below `lam` had equal images but were
unequal, linearity would put one strictly below the other, contradicting strict
monotonicity. Thus the restricted map is injective.

The tags need not be below `lam`. The conclusion includes singleton blocks (`lam = 1`)
and arbitrary successor or limit tags. When `lam = 0` there are no arguments below
`lam`; the nonzero hypothesis records the setup of Definition 4.11.
-/
theorem ordinal_block_separation {lam : Ordinal.{u}} (hlam : lam ≠ 0) :
    (∀ ⦃xi xi' a a' : Ordinal.{u}⦄, xi < xi' → a < lam → a' < lam →
      lam * xi + a < lam * xi' + a') ∧
    ∀ xi : Ordinal.{u},
      StrictMonoOn (fun a ↦ lam * xi + a) (Set.Iio lam) ∧
      Set.InjOn (fun a ↦ lam * xi + a) (Set.Iio lam) := by
  constructor
  · intro xi xi' a a' hxi ha _
    calc
      lam * xi + a < lam * xi + lam := add_lt_add_right ha _
      _ = lam * (xi + 1) := (mul_add_one lam xi).symm
      _ ≤ lam * xi' := mul_le_mul_right (Order.add_one_le_iff.mpr hxi) lam
      _ ≤ lam * xi' + a' := le_self_add
  · intro xi
    have hmono : StrictMonoOn (fun a ↦ lam * xi + a) (Set.Iio lam) :=
      fun _ _ _ _ h ↦ add_lt_add_right h _
    exact ⟨hmono, hmono.injOn⟩

end Paper
