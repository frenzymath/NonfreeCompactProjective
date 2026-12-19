import Paper.Codes.ShapeCardinality

/-!
# Distinct short ordinal lengths for code shapes

Source: the proof of Lemma 4.20, p. 34, of
`literature/nonfree_tree_algebra_lecture.pdf`.
Choose an injection `xi` of shapes below the initial ordinal of the continuum
and take `omega * (xi + 1)`. Left multiplication by nonzero omega and ordinal
successor are injective. The cardinality of this product is below the
continuum, without any regularity assumption on the continuum.
-/

namespace Paper.ShapePaddingCardinality

universe u

/-- The shape bound gives an injection into the initial ordinal of the continuum. -/
lemma shape_embedding (A : CodeAlphabet.{u}) :
    Nonempty (CodeShape A ↪ Cardinal.continuum.{u}.ord.ToType) := by
  rw [← Cardinal.le_def]
  simpa [Cardinal.mk_ord_toType] using shape_count A

/-- A fixed injection of shapes into the initial ordinal of the continuum. -/
noncomputable def shapeEmbed (A : CodeAlphabet.{u}) :
    CodeShape A ↪ Cardinal.continuum.{u}.ord.ToType :=
  Classical.choice (shape_embedding A)

/-- The paper's length assignment: one nonzero countable block per successor index. -/
noncomputable def shapeLength (A : CodeAlphabet.{u}) : CodeShape A → Ordinal.{u} :=
  fun σ => Ordinal.omega0 * ((shapeEmbed A σ : Ordinal.{u}) + 1)

/-- The chosen ordinal length determines the shape. -/
lemma shapeLength_injective (A : CodeAlphabet.{u}) :
    Function.Injective (shapeLength A) := by
  intro σ τ h
  apply (shapeEmbed A).injective
  apply (Ordinal.ToType.mk.symm).injective
  apply Subtype.ext
  change Ordinal.omega0 * ((shapeEmbed A σ : Ordinal.{u}) + 1) =
    Ordinal.omega0 * ((shapeEmbed A τ : Ordinal.{u}) + 1) at h
  have h' := mul_left_cancel₀ Ordinal.omega0_ne_zero h
  exact (Ordinal.add_right_cancel 1).mp (by simpa only [Nat.cast_one] using h')

/-- Every chosen length is at least omega and below the initial continuum ordinal. -/
lemma shapeLength_bounds (A : CodeAlphabet.{u}) (σ : CodeShape A) :
    Ordinal.omega0 ≤ shapeLength A σ ∧
      shapeLength A σ < Cardinal.continuum.{u}.ord := by
  constructor
  · have h : (1 : Ordinal.{u}) ≤ (shapeEmbed A σ : Ordinal.{u}) + 1 :=
      le_add_left (le_refl _)
    simpa only [shapeLength, mul_one] using mul_le_mul_right h Ordinal.omega0
  · rw [Cardinal.lt_ord]
    unfold shapeLength
    rw [Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_add_one]
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
      Cardinal.aleph0_lt_continuum
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (shapeEmbed A σ)).property)
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))

end Paper.ShapePaddingCardinality
