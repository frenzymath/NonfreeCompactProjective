import Paper.BooleanAlgebra.RectangleTest
import Paper.BooleanAlgebra.Regular

/-!
# Regularity of arbitrary Boolean coproduct factors

The rectangle proof of Lemma 6.6 in `literature/nonfree_tree_algebra_lecture.pdf`,
pp. 37–38, applies to every factor of any family of nontrivial Boolean algebras.
This module records that general form for reuse.
-/

universe u v w

namespace Paper.BooleanAlgebra

/-- Every factor of a coproduct of nontrivial Boolean algebras embeds regularly.

Source: the argument of Lemma 6.6, pp. 37–38 of
`literature/nonfree_tree_algebra_lecture.pdf`, generalized to an arbitrary family.

Proof: The rectangle test makes the factor map injective, so its image preserves
positivity and disjointness of an antichain. For a positive ambient element, choose
below it a positive rectangle with finite support `F`. Its entry in the chosen
factor `i` is `a`, taking `a = ⊤` if `i ∉ F`. A maximal antichain in that factor
has a member `p` with `a ⊓ p ≠ ⊥`. Insert `i` into `F` and replace that entry by
`a ⊓ p`, leaving all other entries unchanged. All entries remain positive, so the
new rectangle is positive. It lies below the original rectangle and the image of
`p`. Thus every positive ambient element is compatible with an image member,
which proves maximality. This includes the empty support and a missing chosen
factor. The existence of `i` makes the assertion vacuous for an empty family.
-/
theorem regular_coproduct_factor {ι : Type u} {B : ι → Type v} [∀ i, BooleanAlgebra (B i)]
    [∀ i, Nontrivial (B i)] {H : Type w} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (hcoproduct : Paper.IsBooleanCoproduct B inclusion) (i : ι) :
    IsRegularEmbedding (inclusion i) := by
  classical
  obtain ⟨hrect, hinj, hdense⟩ := Paper.rectangleTest inclusion hcoproduct
  refine ⟨hinj i, ?_⟩
  intro M hM
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ hzero
    apply hM.1.1 a ha
    apply hinj i
    simpa using hzero
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    change Disjoint (inclusion i a) (inclusion i b)
    rw [disjoint_iff, ← map_inf]
    have hab' : a ≠ b := fun h ↦ hab (congrArg (inclusion i) h)
    have hd : a ⊓ b = ⊥ := disjoint_iff.mp (hM.1.2 ha hb hab')
    rw [hd, map_bot]
  · intro x hx
    obtain ⟨F, b, hr, hrx⟩ := hdense x hx
    have hb := (hrect F b).mp hr
    let a : B i := if hi : i ∈ F then b ⟨i, hi⟩ else ⊤
    have ha : a ≠ ⊥ := by
      dsimp only [a]
      split
      · exact hb _
      · exact top_ne_bot
    obtain ⟨p, hp, hap⟩ := hM.2 a ha
    let c : ∀ j : ↥(insert i F), B j.1 := fun j ↦
      if h : j.1 = i then h.symm ▸ (a ⊓ p)
      else b ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 h⟩
    have hc : ∀ j : ↥(insert i F), c j ≠ ⊥ := by
      rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst j
        simpa [c] using (show a ⊓ p ≠ ⊥ from hap)
      · simpa [c, hji] using hb ⟨j, Finset.mem_of_mem_insert_of_ne hj hji⟩
    have hnew := (hrect (insert i F) c).mpr hc
    have hle : Paper.booleanRectangle inclusion (insert i F) c ≤ inclusion i (a ⊓ p) := by
      simpa only [Paper.booleanRectangle, c, dite_eq_left rfl] using
        (Finset.inf_le (Finset.mem_attach (insert i F) ⟨i, Finset.mem_insert_self i F⟩) :
          Paper.booleanRectangle inclusion (insert i F) c ≤
            inclusion i (c ⟨i, Finset.mem_insert_self i F⟩))
    have hleold : Paper.booleanRectangle inclusion (insert i F) c ≤
        Paper.booleanRectangle inclusion F b := by
      apply Finset.le_inf
      intro j _
      by_cases hji : j.1 = i
      · rcases j with ⟨j, hj⟩
        dsimp only at hji
        subst j
        have haeq : a = b ⟨i, hj⟩ := by simp [a, hj]
        calc
          Paper.booleanRectangle inclusion (insert i F) c ≤ inclusion i (a ⊓ p) := hle
          _ ≤ inclusion i a := by rw [map_inf]; exact inf_le_left
          _ = inclusion i (b ⟨i, hj⟩) := congrArg (inclusion i) haeq
      · simpa only [Paper.booleanRectangle, c, dite_eq_right hji] using
          (Finset.inf_le (Finset.mem_attach (insert i F)
            ⟨j.1, Finset.mem_insert_of_mem j.2⟩) :
            Paper.booleanRectangle inclusion (insert i F) c ≤
              inclusion j.1 (c ⟨j.1, Finset.mem_insert_of_mem j.2⟩))
    refine ⟨inclusion i p, ⟨p, hp, rfl⟩, ?_⟩
    change x ⊓ inclusion i p ≠ ⊥
    intro hzero
    apply hnew
    apply le_bot_iff.mp
    calc
      Paper.booleanRectangle inclusion (insert i F) c ≤ x ⊓ inclusion i p :=
        le_inf (hleold.trans hrx) (hle.trans (by rw [map_inf]; exact inf_le_right))
      _ = ⊥ := hzero

end Paper.BooleanAlgebra
