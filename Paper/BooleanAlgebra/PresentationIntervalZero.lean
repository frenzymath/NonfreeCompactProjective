import Paper.BooleanAlgebra.IntervalTermEval
import Paper.BooleanAlgebra.IntervalCellCoe
import Paper.BooleanAlgebra.PresentationCellZero

universe u v w

namespace Paper

/-- The signed-cell zero criterion after meeting a presentation term with any element.

Source: Lemmas 2.10 and 7.13, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Apply presentationTerm_zero_iff_cells in the relative interval with
unit q. Its term value coerces to the ambient value met with q, and each
signed cell coerces to q met with the ambient signed cell. Subtype extensionality
preserves and reflects equality with bottom, including q = bottom. -/
lemma presentationTerm_inf_zero_iff_cells {S : Type v} {B : Type u} [BooleanAlgebra B]
    [Fintype S] (q : B) (t : BooleanTerm S) (b : S → B) :
    t.eval b ⊓ q = ⊥ ↔ ∀ ε : S → Bool, t.eval ε = true →
      q ⊓ Finset.univ.inf (fun s ↦ if ε s then b s else (b s)ᶜ) = ⊥ := by
  classical
  let bs : S → BooleanInterval q := fun s ↦ ⟨b s ⊓ q, inf_le_right⟩
  have hcrit := presentationTerm_zero_iff_cells t bs
  have heval : ((t.eval bs : BooleanInterval q) : B) = t.eval b ⊓ q := by
    simpa [bs] using booleanInterval_term_eval_coe q b t
  constructor
  · intro hz ε hε
    have hc : t.eval bs = (⊥ : BooleanInterval q) := by
      apply Subtype.ext
      have : ((t.eval bs : BooleanInterval q) : B) = ⊥ := by simpa [heval] using hz
      exact this
    have hcell := (hcrit.mp hc) ε hε
    have hcoe := booleanInterval_signedCell_coe q b ε
    have : ((Finset.univ.inf (fun s ↦ if ε s then bs s else (bs s)ᶜ) :
        BooleanInterval q) : B) = ⊥ := by
      exact congrArg Subtype.val hcell
    rw [hcoe] at this
    exact this
  · intro hz
    have hcells : ∀ ε : S → Bool, t.eval ε = true →
        (Finset.univ.inf (fun s ↦ if ε s then bs s else (bs s)ᶜ) : BooleanInterval q) = ⊥ := by
      intro ε hε
      apply Subtype.ext
      rw [booleanInterval_signedCell_coe q b ε]
      exact hz ε hε
    have hc : t.eval bs = (⊥ : BooleanInterval q) := hcrit.mpr hcells
    have he : ((t.eval bs : BooleanInterval q) : B) = ⊥ := by
      exact congrArg Subtype.val hc
    rw [heval] at he
    exact he

end Paper
