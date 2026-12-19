import Paper.BooleanAlgebra.Interval
import Paper.BooleanAlgebra.Presentation

universe u v w

namespace Paper

/-- Evaluation in a relative interval is the ambient term value met with its unit.

Source: Section 2.2 and the first paragraph of the proof of Lemma 7.13, p. 51
of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Induct on the term. Constants use the relative bottom and unit; finite
operations use distributivity. Relative complementation is q meet ambient
complement, so the complement step follows from De Morgan and q meet
complement(q) = bottom. No positivity or finiteness hypothesis is needed. -/
lemma booleanInterval_term_eval_coe {S : Type v} {B : Type u} [BooleanAlgebra B]
    (q : B) (b : S → B) (t : BooleanTerm S) :
    ((t.eval (fun s ↦ (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)) : BooleanInterval q) : B) =
      t.eval b ⊓ q := by
  induction t with
  | symbol s => rfl
  | bot => simp [BooleanTerm.eval]
  | top => simp [BooleanTerm.eval]
  | compl t ih =>
      simp only [BooleanTerm.eval]
      change q ⊓ ((t.eval (fun s ↦ (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)) :
          BooleanInterval q) : B)ᶜ = _
      rw [ih]
      rw [compl_inf]
      simp [inf_sup_left, inf_comm]
  | inf t₁ t₂ ih₁ ih₂ =>
      simp only [BooleanTerm.eval]
      change ((t₁.eval (fun s ↦ (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)) :
          BooleanInterval q) : B) ⊓
        ((t₂.eval (fun s ↦ (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)) :
          BooleanInterval q) : B) = _
      rw [ih₁, ih₂]
      simp [inf_assoc, inf_left_comm, inf_comm]
  | sup t₁ t₂ ih₁ ih₂ =>
      simp only [BooleanTerm.eval]
      change ((t₁.eval (fun s ↦ (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)) :
          BooleanInterval q) : B) ⊔
        ((t₂.eval (fun s ↦ (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)) :
          BooleanInterval q) : B) = _
      rw [ih₁, ih₂]
      exact (inf_sup_right _ _ _).symm

end Paper
