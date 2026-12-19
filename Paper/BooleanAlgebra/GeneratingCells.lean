import Paper.BooleanAlgebra.Presentation
import Paper.BooleanAlgebra.TwoValuedPoints
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite cells below nonzero elements of a generated Boolean algebra

Source: the finite-cell argument of Lemma 2.10 and the generation condition of
Definition 2.15, pp. 5–8 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

/-- A nonzero element of a generated Boolean algebra has a nonzero finite cell
below it, whose signs are supplied by a two-valued homomorphism.

Source: Lemma 2.10 and Definition 2.15, pp. 5–8 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Every element has a finite deciding support: the full signed cylinder
on that support, with signs given by any two-valued homomorphism, lies below
the element or its complement according to its value. A generator has singleton
support, bottom has empty support, complement preserves a support, and meet or
join uses the union of the two supports and the Boolean truth tables. Generation
therefore proves the assertion for every element. Choose a homomorphism sending
the given nonzero element to true using Lemma 2.13. Its deciding cylinder lies
below that element. Every signed factor maps to true, so their finite meet maps
to true and is nonzero. Empty supports and repeated generator values are allowed. -/
theorem exists_finiteSignedCell_below {S B : Type*} [BooleanAlgebra B]
    (x : S → B) (hgen : IsBooleanGenerating x) (b : B) (hb : b ≠ ⊥) :
    ∃ (F : Finset S) (f : BoundedLatticeHom B Bool),
      f b = true ∧
      (F.inf (fun s ↦ if f (x s) then x s else (x s)ᶜ)) ≠ ⊥ ∧
      (F.inf (fun s ↦ if f (x s) then x s else (x s)ᶜ)) ≤ b := by
  classical
  let C (F : Finset S) (f : BoundedLatticeHom B Bool) : B :=
    F.inf fun s ↦ if f (x s) then x s else (x s)ᶜ
  have mono {F G : Finset S} (h : F ⊆ G) (f : BoundedLatticeHom B Bool) :
      C G f ≤ C F f := by
    apply Finset.le_inf
    intro s hs
    exact Finset.inf_le (h hs)
  let U : Set B := {a | ∃ F : Finset S, ∀ f : BoundedLatticeHom B Bool,
    C F f ≤ if f a then a else aᶜ}
  have hU : b ∈ U := by
    apply hgen U
    · intro s
      refine ⟨{s}, ?_⟩
      intro f
      simp [C]
    · refine ⟨∅, ?_⟩
      intro f
      simp [C]
    · intro a ha
      obtain ⟨F, hF⟩ := ha
      refine ⟨F, ?_⟩
      intro f
      have h := hF f
      cases hf : f a <;> simpa [map_compl', hf] using h
    · intro a b ha hb
      obtain ⟨F, hF⟩ := ha
      obtain ⟨G, hG⟩ := hb
      refine ⟨F ∪ G, ?_⟩
      intro f
      have ha' := (mono (G := F ∪ G) Finset.subset_union_left f).trans (hF f)
      have hb' := (mono (G := F ∪ G) Finset.subset_union_right f).trans (hG f)
      cases hfa : f a <;> cases hfb : f b <;>
        simp [hfa, hfb, compl_inf] at ha' hb' ⊢
      · exact ha'.trans le_sup_left
      · exact ha'.trans le_sup_left
      · exact hb'.trans le_sup_right
      · exact ⟨ha', hb'⟩
    · intro a b ha hb
      obtain ⟨F, hF⟩ := ha
      obtain ⟨G, hG⟩ := hb
      refine ⟨F ∪ G, ?_⟩
      intro f
      have ha' := (mono (G := F ∪ G) Finset.subset_union_left f).trans (hF f)
      have hb' := (mono (G := F ∪ G) Finset.subset_union_right f).trans (hG f)
      cases hfa : f a <;> cases hfb : f b <;>
        simp [hfa, hfb, compl_sup] at ha' hb' ⊢
      · exact ⟨ha', hb'⟩
      · exact hb'.trans le_sup_right
      · exact ha'.trans le_sup_left
      · exact ha'.trans le_sup_left
  obtain ⟨F, hF⟩ := hU
  obtain ⟨f, hf⟩ := (twoValuedPoints B).2.2 b hb
  refine ⟨F, f, hf, ?_, ?_⟩
  · have hC : f (C F f) = true := by
      change f (F.inf _) = true
      rw [map_finset_inf]
      apply top_unique
      apply Finset.le_inf
      intro s hs
      cases hfx : f (x s) <;> simp [hfx, map_compl']
    intro hzero
    change C F f = ⊥ at hzero
    rw [hzero, map_bot] at hC
    cases hC
  · simpa only [hf, ↓reduceIte] using hF f

end Paper
