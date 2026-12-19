import Paper.BooleanAlgebra.RelabelComposition
import Mathlib.Data.Fintype.Sum

/-!
Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 2.15, p. 8.
The finite-input reduction also uses the convention of Lemma 2.10, p. 6.
-/

namespace Paper

universe u v w

/-- Every finite Boolean expression can be written using a finite type of symbols.
Source: Definition 2.15, p. 8, and the finite-cell argument of Lemma 2.10, p. 6.
A symbol uses a singleton name type and a constant uses an empty name type. Complement
keeps the names of its argument, and a binary operation uses the disjoint union of
the two finite name types. Renaming back recovers the original expression by induction.
Names need not be distinct, so this also covers repeated generators. -/
theorem BooleanTerm.exists_finite_relabel {S : Type u} (t : BooleanTerm S) :
    ∃ (R : Type u) (_ : Fintype R) (f : R → S) (r : BooleanTerm R), r.relabel f = t := by
  induction t with
  | symbol s => exact ⟨PUnit, inferInstance, fun _ ↦ s, .symbol PUnit.unit, rfl⟩
  | bot => exact ⟨PEmpty, inferInstance, PEmpty.elim, .bot, rfl⟩
  | top => exact ⟨PEmpty, inferInstance, PEmpty.elim, .top, rfl⟩
  | compl t ht =>
      obtain ⟨R, hR, f, r, hr⟩ := ht
      exact ⟨R, hR, f, .compl r, congrArg BooleanTerm.compl hr⟩
  | inf t q ht hq =>
      obtain ⟨R, hR, f, r, hr⟩ := ht
      obtain ⟨T, hT, g, s, hs⟩ := hq
      let := hR
      let := hT
      refine ⟨R ⊕ T, inferInstance, Sum.elim f g,
        .inf (r.relabel Sum.inl) (s.relabel Sum.inr), ?_⟩
      simp only [relabel, relabel_relabel]
      change BooleanTerm.inf (r.relabel f) (s.relabel g) = .inf t q
      rw [hr, hs]
  | sup t q ht hq =>
      obtain ⟨R, hR, f, r, hr⟩ := ht
      obtain ⟨T, hT, g, s, hs⟩ := hq
      let := hR
      let := hT
      refine ⟨R ⊕ T, inferInstance, Sum.elim f g,
        .sup (r.relabel Sum.inl) (s.relabel Sum.inr), ?_⟩
      simp only [relabel, relabel_relabel]
      change BooleanTerm.sup (r.relabel f) (s.relabel g) = .sup t q
      rw [hr, hs]

end Paper
