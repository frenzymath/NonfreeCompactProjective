import Mathlib.Data.Finset.Lattice.Fold
import Paper.BooleanAlgebra.Interval

universe u v w

namespace Paper

/-- A signed cell in a relative interval is its ambient signed cell met with the unit.

Source: the signed-cell restriction in Lemma 7.13, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: For either sign, the coerced restricted input is q meet the ambient
signed input. The negative sign uses relative complementation and De Morgan.
Induct on the finite symbol set, using idempotence of q; the empty interval
meet coerces to q, as required. -/
lemma booleanInterval_signedCell_coe {S : Type v} {B : Type u} [BooleanAlgebra B]
    [Fintype S] (q : B) (b : S → B) (ε : S → Bool) :
    ((Finset.univ.inf (fun s ↦
      if ε s then (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)
      else (⟨b s ⊓ q, inf_le_right⟩ : BooleanInterval q)ᶜ) : BooleanInterval q) : B) =
      q ⊓ Finset.univ.inf (fun s ↦ if ε s then b s else (b s)ᶜ) := by
  classical
  let bs : S → BooleanInterval q := fun s ↦ ⟨b s ⊓ q, inf_le_right⟩
  have hsign (s : S) :
      ((if ε s then bs s else (bs s)ᶜ : BooleanInterval q) : B) =
        q ⊓ (if ε s then b s else (b s)ᶜ) := by
    by_cases hs : ε s = true
    · simp [hs, bs, inf_comm]
    · have hs' : ε s = false := Bool.eq_false_of_not_eq_true hs
      simp only [hs']
      change q ⊓ (b s ⊓ q)ᶜ = q ⊓ (b s)ᶜ
      rw [compl_inf]
      simp [inf_sup_left]
  have hcell : ∀ (F : Finset S),
      ((F.inf (fun s ↦ if ε s then bs s else (bs s)ᶜ) : BooleanInterval q) : B) =
        q ⊓ F.inf (fun s ↦ if ε s then b s else (b s)ᶜ) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [bs]
    | @insert a F ha ih =>
        rw [Finset.inf_insert]
        change ((if ε a then bs a else (bs a)ᶜ : BooleanInterval q) : B) ⊓
          ((F.inf (fun s ↦ if ε s then bs s else (bs s)ᶜ) : BooleanInterval q) : B) = _
        rw [hsign a, ih]
        simp [inf_assoc, inf_left_comm]
  exact hcell Finset.univ

end Paper
