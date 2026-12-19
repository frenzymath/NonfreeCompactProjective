import Paper.BooleanAlgebra.RectangleTest

/-!
# Refining a rectangle by one factor

Source: the rectangle argument in the proof of Lemma 8.4, p. 59 of
`literature/nonfree_tree_algebra_lecture.pdf`, using Lemma 2.17.
-/

universe u v w

namespace Paper

/-- A rectangle can be met with a factor element if that element is nonzero and
compatible with the rectangle's entry in that factor, when present.

Source: Lemma 8.4, p. 59, rectangle step. Insert the distinguished factor into the
finite support and meet its old entry, if present, with the new element. Every new
entry is nonzero, so Lemma 2.17 makes the new rectangle nonzero. It lies below both
the original rectangle and the distinguished factor image. -/
theorem booleanRectangle_inf_factor_ne_bot {ι : Type u} {B : ι → Type v}
    [∀ i, BooleanAlgebra (B i)] [∀ i, Nontrivial (B i)]
    {H : Type w} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (hc : IsBooleanCoproduct B inclusion) (s : Finset ι) (b : ∀ j : s, B j.1)
    (hb : ∀ j : s, b j ≠ ⊥) (i : ι) (a : B i) (ha : a ≠ ⊥)
    (hab : ∀ hi : i ∈ s, b ⟨i, hi⟩ ⊓ a ≠ ⊥) :
    booleanRectangle inclusion s b ⊓ inclusion i a ≠ ⊥ := by
  classical
  let t := insert i s
  let c : ∀ j : t, B j.1 := fun j ↦
    if hji : j.1 = i then
      hji.symm ▸ (if hi : i ∈ s then b ⟨i, hi⟩ ⊓ a else a)
    else
      b ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hji⟩
  have hcpos : ∀ j : t, c j ≠ ⊥ := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst j
      by_cases hi : i ∈ s
      · simpa [c, hi] using hab hi
      · simpa [c, hi] using ha
    · simpa [c, hji] using hb ⟨j, (Finset.mem_insert.mp hj).resolve_left hji⟩
  have hr : booleanRectangle inclusion t c ≠ ⊥ :=
    ((rectangleTest inclusion hc).1 t c).2 hcpos
  have hrold : booleanRectangle inclusion t c ≤ booleanRectangle inclusion s b := by
    apply Finset.le_inf
    intro j _
    have hj : j.1 ∈ t := Finset.mem_insert_of_mem j.2
    have hle : booleanRectangle inclusion t c ≤ inclusion j.1 (c ⟨j.1, hj⟩) :=
      Finset.inf_le (f := fun k : t ↦ inclusion k.1 (c k)) (Finset.mem_attach t ⟨j.1, hj⟩)
    apply hle.trans
    by_cases hji : j.1 = i
    · subst i
      simp [c, j.2]
    · simp [c, hji]
  have hra : booleanRectangle inclusion t c ≤ inclusion i a := by
    have hi : i ∈ t := Finset.mem_insert_self i s
    have hle : booleanRectangle inclusion t c ≤ inclusion i (c ⟨i, hi⟩) :=
      Finset.inf_le (f := fun k : t ↦ inclusion k.1 (c k)) (Finset.mem_attach t ⟨i, hi⟩)
    apply hle.trans
    by_cases his : i ∈ s
    · simp [c, his]
    · simp [c, his]
  intro h
  exact hr (le_bot_iff.mp (h ▸ le_inf hrold hra))

end Paper
