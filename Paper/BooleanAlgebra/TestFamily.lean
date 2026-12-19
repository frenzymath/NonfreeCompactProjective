import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Basic
import Paper.BooleanAlgebra.Knaster
import Paper.BooleanAlgebra.Coproduct

/-!
# Test algebras and their countable coproduct factors

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 7.5, p. 46.

`TestFamily` records the cardinal and the test algebras with their specified generating sets.
The index type is `lam.ord.ToType`, Mathlib's universe-local well-ordered copy of the ordinals
strictly below the initial ordinal of `lam`. It has order type `lam.ord` and cardinality `lam`.
In particular, the family has one test algebra for every stage below that initial ordinal.

For each stage, `TestFamily.factor` uses the existing chosen Boolean coproduct of the
natural-number-indexed constant family. Its tagged symbols distinguish the copies even
though their carriers use the same type. `TestFamily.GGenerators` consists exactly of the
images of the specified generators under these canonical factor maps. No injectivity of a
factor map is assumed in the definition; that is the consequence of Lemma 2.17. The Knaster
and size conclusions about the coproduct in the paragraph after Definition 7.5 are likewise
consequences, rather than additional hypotheses on the family.
-/

open scoped Cardinal

universe u

namespace Paper

/-- A family of test algebras with the hypotheses and specified generating sets of
Definition 7.5, p. 46 of `literature/nonfree_tree_algebra_lecture.pdf`.

Uncountability is imposed separately because Mathlib's regularity also allows `aleph_0`.
The algebra carriers and the cardinal lie in the same universe, so their cardinalities
are compared without a universe lift. No nonzero or nonempty condition is imposed on
the specified generating sets: constants alone generate the two-element algebra.
-/
structure TestFamily where
  /-- The cardinal `lambda` in Definition 7.5, p. 46. -/
  lam : Cardinal.{u}
  /-- Definition 7.5 requires `lambda` to be uncountable. -/
  uncountable : ℵ₀ < lam
  /-- Definition 7.5 requires `lambda` to be regular. -/
  regular : lam.IsRegular
  /-- The countable-power identity assumed in Definition 7.5. -/
  power_aleph0 : lam ^ ℵ₀ = lam
  /-- The test algebras, indexed below the initial ordinal of `lambda` in Definition 7.5. -/
  E : lam.ord.ToType → Type u
  /-- Each test algebra in Definition 7.5 is a Boolean algebra. -/
  [booleanAlgebra : ∀ γ, BooleanAlgebra (E γ)]
  /-- Each test algebra in Definition 7.5 is nontrivial. -/
  [nontrivial : ∀ γ, Nontrivial (E γ)]
  /-- Each test algebra in Definition 7.5 has the Knaster property of Definition 6.14. -/
  knaster : ∀ γ, IsKnaster (E γ)
  /-- Each test algebra in Definition 7.5 has size at most `lambda`. -/
  size_le : ∀ γ, Cardinal.mk (E γ) ≤ lam
  /-- The specified generating set in each test algebra from Definition 7.5. -/
  generators : ∀ γ, Set (E γ)
  /-- The specified set generates under finite Boolean operations, as in Definition 7.5. -/
  generates : ∀ γ, IsBooleanGenerating (fun e : generators γ ↦ (e : E γ))

attribute [instance] TestFamily.booleanAlgebra TestFamily.nontrivial

namespace TestFamily

/-- The stages `gamma < lambda` of Definition 7.5, p. 46, represented in the same universe
as the algebras by Mathlib's ordered type for `lambda`'s initial ordinal. -/
abbrev Index (F : TestFamily.{u}) : Type u := F.lam.ord.ToType

/-- The countable coproduct data for `G_gamma` in Definition 7.5, p. 46.

The underlying presentation uses symbols `(m, e)` with `m : Nat` and `e : E_gamma`,
so equal elements in different copies remain differently tagged symbols. The existing
`booleanCoproduct` obtains its data from the named coproduct-existence theorem, rather
than postponing any data in this definition.
-/
noncomputable def factor (F : TestFamily.{u}) (γ : F.Index) :
    BooleanCoproductData.{0, u, u} (fun _ : ℕ ↦ F.E γ) :=
  booleanCoproduct (fun _ : ℕ ↦ F.E γ)

/-- The factor `G_gamma = *_(m < omega) E_gamma^(m)` of Definition 7.5, p. 46. -/
abbrev G (F : TestFamily.{u}) (γ : F.Index) : Type u := (F.factor γ).Carrier

/-- The Boolean algebra structure on the factor of Definition 7.5, p. 46, supplied by
its coproduct data. -/
noncomputable instance G.booleanAlgebra (F : TestFamily.{u}) (γ : F.Index) :
    BooleanAlgebra (F.G γ) :=
  (F.factor γ).booleanAlgebra

/-- The canonical map of copy `m` of `E_gamma` into `G_gamma`, from Definition 7.5,
p. 46, using the coproduct maps of Definition 2.16. -/
noncomputable def copyInclusion (F : TestFamily.{u}) (γ : F.Index) (m : ℕ) :
    BoundedLatticeHom (F.E γ) (F.G γ) :=
  (F.factor γ).inclusion m

/-- The copied generators of `G_gamma` in Definition 7.5, p. 46, indexed by a copy
number and an element of the specified generating set of `E_gamma`. -/
noncomputable def copiedGenerator (F : TestFamily.{u}) (γ : F.Index) :
    ℕ × F.generators γ → F.G γ :=
  fun p ↦ F.copyInclusion γ p.1 p.2

/-- The specified generating set of `G_gamma` in Definition 7.5, p. 46: exactly the
images of the specified generators in all the natural-number-indexed free copies. -/
noncomputable def GGenerators (F : TestFamily.{u}) (γ : F.Index) : Set (F.G γ) :=
  Set.range (F.copiedGenerator γ)

end TestFamily

end Paper
