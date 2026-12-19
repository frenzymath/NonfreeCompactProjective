import Paper.BooleanAlgebra.Knaster

/-!
# Knaster families with arbitrary index universes

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 6.14, p. 41.
This elementary extension of the indexed definition is used in Lemma 7.2, p. 44.
-/

universe v w

namespace Paper

/-- Knaster selects an uncountable compatible subfamily from an arbitrary index universe.

Source: Definition 6.14, p. 41, and its use in Lemma 7.2, p. 44, of
`literature/nonfree_tree_algebra_lecture.pdf`. The universe extension is elementary.

Proof: Let `R` be the range of the positive family. If `R` is countable, some fiber must
be uncountable, since a countable union of countable fibers would make the index type
countable. That fiber is compatible because its common value is positive. If `R` is
uncountable, apply Knaster to the family of its own elements, indexed in the carrier's
universe. Pull the resulting uncountable compatible set back to the original indices.
Its pullback is uncountable because its image contains the selected values. Distinct
indices with equal values are compatible by positivity; unequal values are compatible
by the selected range family. No injectivity or nontriviality hypothesis is needed. -/
theorem IsKnaster.uncountable_subfamily {L : Type v} [BooleanAlgebra L]
    (hk : IsKnaster L) {J : Type w} (f : J → L)
    (hpos : ∀ j, f j ≠ ⊥) (hJ : ¬ Countable J) :
    ∃ T : Set J, ¬ T.Countable ∧ T.Pairwise (fun i j ↦ f i ⊓ f j ≠ ⊥) := by
  classical
  let R : Set L := Set.range f
  by_cases hRc : R.Countable
  · have : Countable R := hRc.to_subtype
    by_cases hex : ∃ T : Set J, ¬ T.Countable ∧
        T.Pairwise (fun i j ↦ f i ⊓ f j ≠ ⊥)
    · exact hex
    · exfalso
      apply hJ
      have hfiber : ∀ a : R,
          (Set.preimage f ({(a : L)} : Set L)).Countable := by
        intro a
        by_contra ha
        apply hex
        refine ⟨f ⁻¹' ({(a : L)} : Set L), ha, ?_⟩
        intro i hi j hj hij
        have hfi : f i = (a : L) := by simpa using hi
        have hfj : f j = (a : L) := by simpa using hj
        rw [hfi, hfj]
        have hpi := hpos i
        rw [hfi] at hpi
        simpa only [inf_idem] using hpi
      have hcount : (Set.univ : Set J).Countable := by
        apply (Set.countable_iUnion hfiber).mono
        intro i hi
        refine Set.mem_iUnion.2 ⟨⟨f i, ⟨i, rfl⟩⟩, ?_⟩
        exact rfl
      exact Set.countable_univ_iff.mp hcount
  · have hRpos : ∀ a ∈ R, a ≠ ⊥ := by
      rintro a ⟨i, hi⟩
      rw [← hi]
      exact hpos i
    obtain ⟨T, hTunc, hTpair⟩ := hk R hRc (fun a : R ↦ a.1) (by
      intro a
      exact hRpos a.1 a.2)
    let S : Set J := {i | f i ∈ (fun a : R ↦ a.1) '' T}
    have hSunc : ¬ S.Countable := by
      intro hSc
      have hTimage : ((fun a : R ↦ a.1) '' T).Countable := by
        apply (hSc.image f).mono
        intro x hx
        rcases hx with ⟨ri, hriT, rfl⟩
        rcases ri.2 with ⟨i, hi⟩
        have hiS : i ∈ S := by
          change f i ∈ (fun a : R ↦ a.1) '' T
          rw [hi]
          exact ⟨ri, hriT, rfl⟩
        exact ⟨i, hiS, hi⟩
      have hTcount : T.Countable := by
        apply Set.countable_of_injective_of_countable_image
          (s := T) (f := fun a : R ↦ a.1)
        · intro a ha b hb hab
          exact Subtype.ext hab
        · exact hTimage
      exact hTunc hTcount
    refine ⟨S, hSunc, ?_⟩
    intro i hi j hj hij
    rcases hi with ⟨ri, hriT, hri⟩
    rcases hj with ⟨rj, hrjT, hrj⟩
    by_cases heq : f i = f j
    · rw [heq]
      simpa only [inf_idem] using hpos j
    · have hne : ri ≠ rj := by
        intro he
        apply heq
        calc
          f i = (ri : L) := hri.symm
          _ = (rj : L) := congrArg Subtype.val he
          _ = f j := hrj
      have hp := hTpair hriT hrjT hne
      simpa [hri, hrj] using hp

end Paper
