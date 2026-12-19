import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.OrderDensity
import Mathlib.Order.Hom.BoundedLattice

/-!
# The countable chain condition under a dense embedding

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 6.10, first assertion,
p. 39, and the completion step of Proposition 7.3, p. 45. This is the dense-subalgebra
argument with the old algebra identified by an injective Boolean homomorphism.
-/

universe u v

namespace Paper.BooleanAlgebra

/-- A dense Boolean embedding of a ccc algebra makes its target ccc.

Source: Lemma 6.10, first assertion, p. 39, and Proposition 7.3, ccc paragraph,
p. 45 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: For each member `x` of a positive antichain `s` in the target, density supplies
a positive image `f (a x)` below `x`. Preservation of bottom makes `a x` positive.
For two distinct members of `s`, the images of the chosen elements are disjoint.
Meet preservation and injectivity show that the chosen domain elements are disjoint.
They are also distinct: equality would give a common positive image below two disjoint
members of `s`. Hence their range is a positive antichain in the domain, countable by
ccc there. The injection from `s` into that range makes `s` countable. This includes
empty antichains and trivial algebras, and does not use completeness.
-/
theorem isCCC_of_dense_embedding {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (f : BoundedLatticeHom A B)
    (hf : Function.Injective f) (hdense : Paper.IsOrderDense (Set.range f))
    (hA : IsCCC A) : IsCCC B := by
  classical
  intro s hs hpair
  choose w hw_range hw_pos hw_le using fun x : s ↦
    hdense x (bot_lt_iff_ne_bot.mpr (hs x.1 x.2))
  choose a ha using hw_range
  have hapos : ∀ x : s, a x ≠ ⊥ := by
    intro x hz
    have hwzero : w x = ⊥ := by rw [← ha x, hz, map_bot]
    exact (ne_of_gt (hw_pos x)) hwzero
  have had : ∀ x y : s, x ≠ y → Disjoint (a x) (a y) := by
    intro x y hxy
    rw [disjoint_iff]
    apply hf
    rw [map_inf, map_bot, ha, ha]
    exact disjoint_iff.mp
      ((hpair.disjoint_of_ne x.2 y.2 (fun h ↦ hxy (Subtype.ext h))).mono
        (hw_le x) (hw_le y))
  have hai : Function.Injective a := by
    intro x y hxy
    by_contra hne
    have hself : Disjoint (a x) (a x) := by simpa [← hxy] using had x y hne
    exact hapos x (disjoint_self.mp hself)
  have hcount : (Set.range a).Countable := by
    apply hA
    · rintro _ ⟨x, rfl⟩
      exact hapos x
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      exact had x y (ne_of_apply_ne a hxy)
  have : Countable (Set.range a) := hcount.to_subtype
  have : Countable s := by
    let g : s → Set.range a := fun x ↦ ⟨a x, ⟨x, rfl⟩⟩
    apply (show Function.Injective g from ?_).countable
    intro x y hxy
    exact hai (congrArg Subtype.val hxy)
  exact (inferInstance : Countable s).to_set

end Paper.BooleanAlgebra
