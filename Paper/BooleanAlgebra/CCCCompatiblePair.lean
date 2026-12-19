import Paper.BooleanAlgebra.CCC

/-!
# Compatible pairs in uncountable positive families

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.18, p. 9,
and the ccc argument in Lemma 7.2, p. 44.
-/

universe v w

namespace Paper

/-- An uncountable positive indexed family in a ccc Boolean algebra has a compatible pair.

Source: Definition 2.18, p. 9, as used in the proof of Lemma 7.2, p. 44, of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: If every distinct pair of indices had zero meet, the range would be a positive
antichain, so ccc would make it countable. The family map would also be injective:
equal values at distinct indices would have zero self-meet, contradicting positivity.
An injection into the countable range would make the index type countable, contrary
to the hypothesis. The argument allows repeated family values and arbitrary index
universes, and needs no nontriviality assumption. -/
theorem BooleanAlgebra.IsCCC.exists_compatible_pair {L : Type v} [BooleanAlgebra L]
    (hc : BooleanAlgebra.IsCCC L) {J : Type w} (f : J → L)
    (hpos : ∀ j, f j ≠ ⊥) (hJ : ¬ Countable J) :
    ∃ i j : J, i ≠ j ∧ f i ⊓ f j ≠ ⊥ := by
  classical
  by_contra hn
  push Not at hn
  let R : Set L := Set.range f
  have hRpos : ∀ a ∈ R, a ≠ ⊥ := by
    rintro a ⟨i, hi⟩
    rw [← hi]
    exact hpos i
  have hRpair : R.PairwiseDisjoint id := by
    intro a ha b hb hab
    rcases ha with ⟨i, hi⟩
    rcases hb with ⟨j, hj⟩
    apply disjoint_iff.mpr
    have hij : i ≠ j := by
      intro he
      apply hab
      rw [← hi, ← hj, he]
    simpa [hi, hj] using hn i j hij
  have hRc : R.Countable := hc R hRpos hRpair
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hz := hn i j hne
    apply hpos i
    have hz' : f i ⊓ f i = (⊥ : L) := by simpa [hij] using hz
    simpa only [inf_idem] using hz'
  have : Countable R := hRc.to_subtype
  let e : J → R := fun i ↦ ⟨f i, ⟨i, rfl⟩⟩
  have he : Function.Injective e := by
    intro i j hij
    exact hinj (congrArg (fun z : R ↦ (z : L)) hij)
  exact hJ he.countable

end Paper
