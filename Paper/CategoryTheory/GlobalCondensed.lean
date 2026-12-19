import Paper.CategoryTheory.GlobalCondensedCommonBound

/-!
# The global category of condensed abelian groups

Source: `literature/nonfree_tree_algebra_lecture.pdf`, §10.5, p. 73,
paragraph beginning “The bounded categories can now be combined”.

Objects are bounded representatives. Morphisms are quotients of finite paths
of restriction maps and formal inverses of the extension units from
Proposition 10.16. Identities are empty paths and composition is concatenation,
with the localization relations imposed by Mathlib. The equivalence below
identifies these morphisms with bounded arrows at every common larger bound.

Every strong-limit cardinal in the auxiliary universe is allowed; no greatest
bound is chosen. Coefficients use the auxiliary universe of Definition 10.4 and the
corrected Proposition 10.16, with no cardinal bound on their values. This construction does
not identify the category with Mathlib's universe-indexed `CondensedAb`.
-/

universe u

open CategoryTheory

namespace Paper

/-- The global condensed abelian category of §10.5, p. 73.
Its explicit morphisms, composition, and category laws are Mathlib's
localization of bounded representatives at the chosen extension units. -/
abbrev GlobalCondensedCategory :=
  MorphismProperty.Localization globalCondensedTransitions.{u}

/-- Objects of the global category assembled in §10.5, p. 73. -/
abbrev GlobalCondensedObject := GlobalCondensedCategory.{u}

/-- The common-bound description of global morphisms, §10.5, p. 73.
The forward map uses the specified transition isomorphisms and the canonical
bounded inclusion. The inverse is determined uniquely by the named
common-bound theorem; it does not introduce unspecified category data. -/
noncomputable def globalCondensedHomEquiv
    (A B : BoundedCondensedRepresentative.{u}) {κ : Cardinal.{u}}
    (hκ : IsUncountableStrongLimit κ) (hA : A.bound < κ) (hB : B.bound < κ) :
    ((globalBoundedExtension A.hbound hκ hA).obj A.obj ⟶
      (globalBoundedExtension B.hbound hκ hB).obj B.obj) ≃
        (A.toGlobal ⟶ B.toGlobal) :=
  Equiv.ofBijective _ (globalCondensedCommonBoundMap_bijective A B hκ hA hB)

end Paper
