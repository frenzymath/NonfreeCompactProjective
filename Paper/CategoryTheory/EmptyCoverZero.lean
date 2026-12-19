import Mathlib.Algebra.Category.Grp.Zero
import Paper.CategoryTheory.SheafEqualizer

/-!
# Sections over the empty test space

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 10.2, p. 66,
the sentence “The empty cover of ∅ forces M(∅)=0”.

The result uses any object of the bounded test-space category whose underlying
space is empty. In the category of abelian groups, being a zero object means
precisely that every section is zero; it does not mean literal equality of
bundled objects with a chosen representative of the zero group.
-/

universe u

open CategoryTheory Opposite

namespace Paper

/-- An abelian sheaf has zero sections on every empty test space.

Source: Definition 10.2, p. 66 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: apply `sheafEqualizerCriterion` to the family indexed by `Empty` over
`U`. Joint surjectivity is vacuous because `U.obj` is empty. There is one empty
family of local sections, and its overlap compatibility is also vacuous. The
criterion therefore supplies a unique section of `M(U)`, with no conditions
on that section. Any two sections are equal by this uniqueness, so the group
is a subsingleton. Its zero element is consequently its only element, and
`AddCommGrpCat.isZero_of_subsingleton` says it is a zero object.

The bound `ℵ₀ ≤ κ` is enough for the previously constructed topology and its
equalizer criterion; in particular it holds for the paper's uncountable
strong-limit `κ`. No bound on the size of `M(U)` is assumed. The empty-space
hypothesis is essential, and no conclusion about values on nonempty test
spaces is asserted.
-/
theorem sheaf_isZero_of_isEmpty
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (M : AbelianPresheaf κ)
    (hM : Presheaf.IsSheaf (generatedTopology κ hκ) M)
    (U : TestSpaceCategory κ) [IsEmpty U.obj] :
    Limits.IsZero (M.obj (op U)) := by
  have hbot : (⊥ : Sieve U) ∈ generatedTopology κ hκ U := by
    apply (coveringCoverage κ hκ).mem_toGrothendieck_sieves_of_superset
      (R := Presieve.ofArrows (fun _ : Empty ↦ U) (fun _ ↦ 𝟙 U))
    · simp [Presieve.ofArrows_of_isEmpty]
    · exact ⟨Empty, inferInstance, (fun _ ↦ U), (fun _ ↦ 𝟙 U),
        (fun x ↦ isEmptyElim x), rfl⟩
  have hT := Sheaf.isTerminalOfBotCover
    (⟨M, hM⟩ : Sheaf (generatedTopology κ hκ) AddCommGrpCat) U hbot
  exact (Limits.isZero_zero _).of_iso (hT.uniqueUpToIso (Limits.isZero_zero _).isTerminal)

end Paper
