import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.BinaryRectangle

universe u v w

namespace Paper

/-- A rectangle below the insertion unit is zero precisely when one entry is zero.

Source: Definition 7.1 and the two applications of Lemma 2.17 in Lemma 7.13,
p. 51 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: The rectangle has first product coordinate bottom and second coordinate
the completion image of the binary-coproduct rectangle. The completion
embedding reflects zero, and the binary rectangle test separates its two
entries. Positivity makes the old interval nontrivial. The old entry may be
zero and the complementary interval may be trivial. -/
lemma positiveInsertion_rectangle_zero_iff {C G : Type u} [CompleteBooleanAlgebra C]
    [BooleanAlgebra G] [Nontrivial G] (u : C) (hu : ⊥ < u)
    (a : C) (ha : a ≤ u) (g : G) :
    positiveInsertionOldHom C G u a ⊓ positiveInsertionInserted C G u g = ⊥ ↔
      a = ⊥ ∨ g = ⊥ := by
  classical
  let K := insertionCoproduct C G u
  let D := insertionCompletion C G u
  let aa : BooleanInterval u := ⟨a, ha⟩
  let : Nontrivial (BooleanInterval u) :=
    ⟨⟨⟨⊥, hu.le⟩, ⟨u, le_rfl⟩, by
      intro h
      exact (ne_of_gt hu) (congrArg (fun x : BooleanInterval u ↦ (x : C)) h).symm⟩⟩
  let : ∀ i, Nontrivial (insertionFactor C G u i) := by
    intro i
    cases i <;> infer_instance
  have hrect := (binaryRectangleTest K.inclusion K.isCoproduct).1 aa g
  have hzero : D.embedding (K.inclusion false aa ⊓ K.inclusion true g) = ⊥ ↔
      K.inclusion false aa ⊓ K.inclusion true g = ⊥ := by
    constructor
    · intro h
      exact D.embedding_injective (h.trans (map_bot D.embedding).symm)
    · intro h
      rw [h, map_bot]
  have hform : positiveInsertionOldHom C G u a ⊓ positiveInsertionInserted C G u g =
      ((⊥ : BooleanInterval uᶜ), D.embedding (K.inclusion false aa ⊓ K.inclusion true g)) := by
    apply Prod.ext
    · apply Subtype.ext
      change (a ⊓ uᶜ) ⊓ (⊥ : C) = ⊥
      simp
    · change D.embedding (K.inclusion false ⟨a ⊓ u, inf_le_right⟩) ⊓
        D.embedding (K.inclusion true g) = _
      rw [← map_inf]
      congr 3
      exact Subtype.ext (inf_eq_left.mpr ha)
  rw [hform]
  have hprod : ((⊥ : BooleanInterval uᶜ), D.embedding
      (K.inclusion false aa ⊓ K.inclusion true g)) = ⊥ ↔
      D.embedding (K.inclusion false aa ⊓ K.inclusion true g) = ⊥ := by
    constructor
    · exact fun h ↦ congrArg Prod.snd h
    · intro h
      exact Prod.ext rfl h
  rw [hprod, hzero]
  have haa : aa = ⊥ ↔ a = ⊥ := ⟨fun h ↦ congrArg Subtype.val h,
    fun h ↦ Subtype.ext h⟩
  constructor
  · intro h
    by_contra hn
    have han : aa ≠ ⊥ := fun hz ↦ hn (Or.inl (haa.mp hz))
    have hgn : g ≠ ⊥ := fun hz ↦ hn (Or.inr hz)
    exact (hrect.mpr ⟨han, hgn⟩) h
  · rintro (h | h)
    · rw [haa.mpr h, map_bot, bot_inf_eq]
    · rw [h, map_bot, inf_bot_eq]

end Paper
