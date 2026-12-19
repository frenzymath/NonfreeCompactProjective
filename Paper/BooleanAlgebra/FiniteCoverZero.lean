import Mathlib.Data.Finset.Lattice.Fold
import Paper.BooleanAlgebra.Hom

universe u v w

namespace Paper

/-- A Boolean homomorphism carries a finite cover and its complement to a zero test.

Source: the finite partition argument of Lemma 7.13, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Write v for the finite join of the source pieces. Its image and the
image of its complement have join top. A vanishing element has zero meet
with each image. Conversely, the hypotheses on the pieces imply zero meet
with their image join, and the complement hypothesis then implies zero by
distributing the meet over that two-piece cover. No disjointness, positivity,
or injectivity is needed; the finite family may be empty. -/
theorem hom_zero_iff_finite_cover {A : Type u} {B : Type v} {ι : Type w}
    [BooleanAlgebra A] [BooleanAlgebra B]
    (f : BoundedLatticeHom A B) (F : Finset ι) (a : ι → A) (y : B) :
    y = ⊥ ↔ (y ⊓ f ((F.sup a)ᶜ) = ⊥) ∧ (∀ i ∈ F, y ⊓ f (a i) = ⊥) := by
  classical
  have hsup : f (F.sup a) = F.sup (fun i ↦ f (a i)) := by
    rw [map_finset_sup]
    rfl
  have hsplit : f ((F.sup a)ᶜ) ⊔ f (F.sup a) = ⊤ := by
    rw [map_compl' f (F.sup a)]
    exact compl_sup_eq_top
  constructor
  · rintro rfl
    simp
  · rintro ⟨hcomp, hpieces⟩
    have hv : y ⊓ f (F.sup a) = ⊥ := by
      rw [hsup, inf_comm, Finset.sup_inf_distrib_right, Finset.sup_eq_bot_iff]
      intro i hi
      simpa [inf_comm] using hpieces i hi
    calc
      y = y ⊓ (⊤ : B) := by rw [inf_top_eq]
      _ = y ⊓ (f ((F.sup a)ᶜ) ⊔ f (F.sup a)) := by rw [hsplit]
      _ = (y ⊓ f ((F.sup a)ᶜ)) ⊔ (y ⊓ f (F.sup a)) := inf_sup_left _ _ _
      _ = ⊥ := by rw [hcomp, hv, sup_bot_eq]

end Paper
