import Paper.BooleanAlgebra.TestFamily
import Paper.BooleanAlgebra.Coproduct
import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.CompletionTheorem

/-!
# The complete target algebra

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 8.3, p. 59.

For a test family `F`, the dense algebra is the Boolean coproduct of all its factors
`F.G gamma`, and the target is a completion of that coproduct. `TargetData` retains both
choices, including the canonical factor maps and the specified dense embedding. The
coproduct and completion carriers may lie in independent universes. `TestFamily.target`
makes the choices in the universe of the test algebras using the existing existence theorems.

The construction applies to any test family of Definition 7.5. For the proof of Theorem 8.2
one uses the special family supplied by Proposition 7.22, as prescribed in Definition 8.3.
Completeness is part of the completion data. The nontriviality assertion following the
definition is a consequence of the rectangle test and the completion embedding, and no
countable chain condition on the target is included in the data.
-/

universe u v w

namespace Paper

/-- The coproduct `H = *_(gamma < lambda) G_gamma` and its completion `Q` in Definition 8.3,
p. 59 of `literature/nonfree_tree_algebra_lecture.pdf`.

These are the existing coproduct and completion notions of Definitions 2.16 and 6.1,
including their maps and universal property or density. Keeping them as data permits
any choices of coproduct and completion, with no extra algebraic hypotheses.
-/
structure TargetData (F : TestFamily.{u}) where
  /-- The coproduct of the factors from Definition 8.3, p. 59. -/
  coproduct : BooleanCoproductData.{u, u, v} F.G
  /-- The completion of that coproduct from Definition 8.3, p. 59. -/
  completion : BooleanCompletionData.{v, w} coproduct.Carrier

namespace TargetData

/-- The dense coproduct algebra `H` of Definition 8.3, p. 59. -/
abbrev H {F : TestFamily.{u}} (T : TargetData.{u, v, w} F) : Type v :=
  T.coproduct.Carrier

/-- The Boolean algebra structure on `H` from its coproduct data in Definition 8.3, p. 59. -/
instance H.booleanAlgebra {F : TestFamily.{u}} (T : TargetData.{u, v, w} F) :
    BooleanAlgebra T.H :=
  T.coproduct.booleanAlgebra

/-- The complete target algebra `Q` of Definition 8.3, p. 59. -/
abbrev Q {F : TestFamily.{u}} (T : TargetData.{u, v, w} F) : Type w :=
  T.completion.Carrier

/-- The complete Boolean algebra structure on `Q` from Definition 8.3, p. 59. -/
instance Q.completeBooleanAlgebra {F : TestFamily.{u}} (T : TargetData.{u, v, w} F) :
    CompleteBooleanAlgebra T.Q :=
  T.completion.completeBooleanAlgebra

/-- The canonical factor map `G_gamma -> H` in Definition 8.3, p. 59. -/
def factorToH {F : TestFamily.{u}} (T : TargetData.{u, v, w} F) (γ : F.Index) :
    BoundedLatticeHom (F.G γ) T.H :=
  T.coproduct.inclusion γ

/-- The specified dense Boolean embedding `H -> Q` in Definition 8.3, p. 59.

Its injectivity and order density are retained in `T.completion.embedding_injective`
and `T.completion.orderDense`, respectively.
-/
def embedding {F : TestFamily.{u}} (T : TargetData.{u, v, w} F) :
    BoundedLatticeHom T.H T.Q :=
  T.completion.embedding

/-- The canonical map `G_gamma -> H -> Q` used just after Definition 8.3, p. 59. -/
noncomputable def factorToQ {F : TestFamily.{u}} (T : TargetData.{u, v, w} F)
    (γ : F.Index) :
    BoundedLatticeHom (F.G γ) T.Q :=
  T.embedding.comp (T.factorToH γ)

/-- The map of the `m`-th free copy of `E_gamma` into `Q`, using the two levels of
coproducts described after Definition 8.3, p. 59. -/
noncomputable def copyToQ {F : TestFamily.{u}} (T : TargetData.{u, v, w} F)
    (γ : F.Index) (m : ℕ) : BoundedLatticeHom (F.E γ) T.Q :=
  (T.factorToQ γ).comp (F.copyInclusion γ m)

end TargetData

/-- A chosen target of Definition 8.3, p. 59, for the specified test family.

The coproduct data come from `booleanCoproduct` (Definition 2.16). The completion data
come from the existence clause of `booleanCompletion_exists_unique` (Proposition 6.5).
Only those named existence proofs are postponed in their own modules; no data here
are defined by `sorry`.
-/
noncomputable def TestFamily.target (F : TestFamily.{u}) : TargetData.{u, u, u} F where
  coproduct := booleanCoproduct F.G
  completion := Classical.choice
    (booleanCompletion_exists_unique.{u, u, u} (booleanCoproduct F.G).Carrier).1

end Paper
