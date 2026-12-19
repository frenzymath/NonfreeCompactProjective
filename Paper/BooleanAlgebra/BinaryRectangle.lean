import Paper.BooleanAlgebra.RectangleTest

/-!
# Rectangles in a binary Boolean coproduct

Source: Lemma 2.17, pp. 8--9 of `literature/nonfree_tree_algebra_lecture.pdf`.
The two-factor form is used in the density proof of Proposition 7.3, p. 45.
-/

universe u v

namespace Paper

/-- The rectangle test for two factors, including a rectangle below every positive element.

Source: Lemma 2.17 and its application in Proposition 7.3, p. 45 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Apply the rectangle criterion to the full support `{false, true}`. For the
existence assertion, extend the entries of an arbitrary nonzero rectangle by top
on the missing factors. The full-support rectangle has nonzero entries and lies
below each entry of the original rectangle, hence below the given element.
-/
theorem binaryRectangleTest {B : Bool → Type u} [∀ i, BooleanAlgebra (B i)]
    [∀ i, Nontrivial (B i)] {H : Type v} [BooleanAlgebra H]
    (inclusion : ∀ i, BoundedLatticeHom (B i) H)
    (hcoproduct : IsBooleanCoproduct B inclusion) :
    (∀ (a : B false) (b : B true),
      inclusion false a ⊓ inclusion true b ≠ ⊥ ↔ a ≠ ⊥ ∧ b ≠ ⊥) ∧
    (∀ x : H, x ≠ ⊥ → ∃ (a : B false) (b : B true),
      a ≠ ⊥ ∧ b ≠ ⊥ ∧ inclusion false a ⊓ inclusion true b ≤ x) := by
  classical
  have hrect (v : ∀ i, B i) :
      booleanRectangle inclusion Finset.univ (fun i ↦ v i.val) =
        inclusion false (v false) ⊓ inclusion true (v true) := by
    unfold booleanRectangle
    calc
      _ = Finset.univ.inf (fun i ↦ inclusion i (v i)) := Finset.inf_attach _ _
      _ = _ := by simp [Fintype.univ_bool, inf_comm]
  have ht := rectangleTest inclusion hcoproduct
  have hpair : ∀ (a : B false) (b : B true),
      inclusion false a ⊓ inclusion true b ≠ ⊥ ↔ a ≠ ⊥ ∧ b ≠ ⊥ := by
    intro a b
    let v : ∀ i, B i := fun i ↦ match i with
      | false => a
      | true => b
    rw [← hrect v, ht.1]
    constructor
    · intro h
      exact ⟨h ⟨false, Finset.mem_univ _⟩, h ⟨true, Finset.mem_univ _⟩⟩
    · rintro ⟨ha, hb⟩ ⟨i, hi⟩
      cases i
      · exact ha
      · exact hb
  refine ⟨hpair, ?_⟩
  intro x hx
  obtain ⟨F, b, hb, hbx⟩ := ht.2.2 x hx
  let v : ∀ i, B i := fun i ↦ if h : i ∈ F then b ⟨i, h⟩ else ⊤
  have hv : ∀ i, v i ≠ ⊥ := by
    intro i
    by_cases hi : i ∈ F
    · simpa only [v, dite_eq_left hi] using (ht.1 F b).mp hb ⟨i, hi⟩
    · simpa only [v, dite_eq_right hi] using (top_ne_bot : (⊤ : B i) ≠ ⊥)
  refine ⟨v false, v true, hv false, hv true, le_trans ?_ hbx⟩
  unfold booleanRectangle
  apply Finset.le_inf
  intro i hi
  have hle : inclusion false (v false) ⊓ inclusion true (v true) ≤
      inclusion i.val (v i.val) := by
    rcases i with ⟨i, hi⟩
    cases i
    · exact inf_le_left
    · exact inf_le_right
  simpa only [v, dite_eq_left i.property] using hle

end Paper
