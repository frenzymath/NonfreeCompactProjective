import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Hom.BoundedLattice
import Paper.BooleanAlgebra.TwoValuedPoints

/-!
# Separation by two-valued Boolean homomorphisms

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the paragraph immediately after
Lemma 2.13, p. 7, and its use in the construction after Definition 2.15, p. 8.

The two-element Boolean algebra is Mathlib's `Bool`. A `BoundedLatticeHom` between
Boolean algebras preserves complements automatically, so it is precisely a Boolean
homomorphism in the source's sense. No nontriviality hypothesis is needed.
-/

namespace Paper

/-- Two-valued homomorphisms separate distinct elements of every Boolean algebra.

Source: the separation paragraph immediately after Lemma 2.13, p. 7 of
`literature/nonfree_tree_algebra_lecture.pdf`; used in the concrete presentation
construction after Definition 2.15, p. 8.

Proof: For distinct `p` and `q`, put
`r = (p ⊓ qᶜ) ⊔ (q ⊓ pᶜ)`. This element is nonzero. Indeed, if it were zero,
both joinands would be zero. Distributing `p ⊓ (q ⊔ qᶜ)` gives
`p = (p ⊓ q) ⊔ (p ⊓ qᶜ) = p ⊓ q`, hence `p ≤ q`. Exchanging `p` and `q`
gives `q ≤ p`, contradicting their distinctness.

The last assertion of Lemma 2.13 (`Paper.twoValuedPoints`) supplies a Boolean
homomorphism `f : D → Bool` with `f r = true`. If `f p = f q`, preservation of
meets, joins, and complements evaluates each of `f (p ⊓ qᶜ)` and `f (q ⊓ pᶜ)`
to the meet of one value with its complement, namely `false`. Thus `f r = false`,
contradicting `f r = true`. Therefore `f p ≠ f q`.

For a trivial Boolean algebra the hypothesis `p ≠ q` is impossible, so the statement
also covers that edge case. -/
theorem existsTwoValuedHomSeparating (D : Type*) [BooleanAlgebra D]
    {p q : D} (hpq : p ≠ q) :
    ∃ f : BoundedLatticeHom D Bool, f p ≠ f q := by
  have hdiff : symmDiff p q ≠ ⊥ := fun h ↦ hpq (symmDiff_eq_bot.mp h)
  obtain ⟨f, hf⟩ := (twoValuedPoints D).2.2 (symmDiff p q) hdiff
  refine ⟨f, ?_⟩
  intro heq
  rw [map_symmDiff', heq, symmDiff_self] at hf
  cases hf

end Paper
