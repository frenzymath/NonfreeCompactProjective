import Paper.Tree.Cells
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# The total form of the tree cell criterion

Source: Lemma 3.14 and Definition 3.13, pp. 16–17 of the supplied lecture notes.
-/

namespace Paper

universe u

/-- The cell criterion also applies to arbitrary finite sign sets, including overlaps.

Source: Lemma 3.14 and the total cell formula of Definition 3.13, pp. 16–17 of
`literature/nonfree_tree_algebra_lecture.pdf`. The proof is the source proof: a nonzero
cell is below all forced generators, so both obstructions would force it below zero.
Conversely the characteristic assignment of the forced set satisfies the relations under
the two conditions and extends to a homomorphism sending the cell to one. Overlaps are
already excluded by the first condition, since the forced set contains the positive set.
The proof uses a powerset two-element algebra in the presentation's universe.
-/
theorem Tree.cell_nonzero_iff_total {L : Set (Ordinal.{u})} (I : Tree L)
    (P N : Finset I.Node) :
    I.signedCell P N ≠ ⊥ ↔
      (∀ z ∈ N, z ∉ I.forcedSet P) ∧
      ∀ η ∈ P, η.length = Ordinal.omega0 → ∀ i : ℕ,
        η.restrict i 1 ∉ I.forcedSet P ∨ η.restrict i 2 ∉ I.forcedSet P := by
  classical
  let c := I.signedCell P N
  have r0 (η : I.Node) (hη : η.length = Ordinal.omega0) (i : ℕ) :
      I.generator η ⊓ I.generator (η.restrict i 0) = I.generator η := by
    apply I.presentation.generator_satisfies
      (⟨.inf (.symbol η) (.symbol (η.restrict i 0)), .symbol η⟩ : BooleanEquation I.Node)
    rw [I.algebraData.presentation_relations]
    exact ⟨η, hη, i, Or.inl rfl⟩
  have r12 (η : I.Node) (hη : η.length = Ordinal.omega0) (i : ℕ) :
      I.generator η ⊓ I.generator (η.restrict i 1) ⊓
        I.generator (η.restrict i 2) = ⊥ := by
    apply I.presentation.generator_satisfies
      (⟨.inf (.inf (.symbol η) (.symbol (η.restrict i 1)))
        (.symbol (η.restrict i 2)), .bot⟩ : BooleanEquation I.Node)
    rw [I.algebraData.presentation_relations]
    exact ⟨η, hη, i, Or.inr rfl⟩
  have hcP (η : I.Node) (hη : η ∈ P) : c ≤ I.generator η :=
    inf_le_left.trans (Finset.inf_le hη)
  have hcT (z : I.Node) (hz : z ∈ I.forcedSet P) : c ≤ I.generator z := by
    rcases hz with hz | ⟨η, hη, hbranch, i, rfl⟩
    · exact hcP z hz
    · exact (hcP η hη).trans (inf_eq_left.mp (r0 η hbranch i))
  constructor
  · intro hc
    constructor
    · intro z hz hforced
      apply hc
      exact bot_unique ((le_inf (hcT z hforced)
        (inf_le_right.trans (Finset.inf_le hz))).trans_eq inf_compl_eq_bot)
    · intro η hη hbranch i
      by_contra! hbad
      apply hc
      exact bot_unique ((le_inf (le_inf (hcP η hη) (hcT _ hbad.1))
        (hcT _ hbad.2)).trans_eq (r12 η hbranch i))
  · rintro ⟨hN, hpair⟩
    have hfinite (η : I.Node) (hη : η.length = Ordinal.omega0) (i : ℕ) (m : Fin 3) :
        (η.restrict i m).length < Ordinal.omega0 := by
      rcases η with ⟨v, hv⟩
      cases v with
      | root =>
          exact (Ordinal.omega0_ne_zero.{u} hη.symm).elim
      | terminal xs a =>
          exact ((Ordinal.natCast_lt_omega0 (n := xs.length + 1)).ne hη).elim
      | branch f =>
          simpa [Tree.Node.restrict, Tree.Node.length, RawNode.restrict,
            RawNode.length, List.length_ofFn] using
            (Ordinal.natCast_lt_omega0 (n := i + 1))
    have hbranchP (η : I.Node) (hη : η.length = Ordinal.omega0)
        (hforced : η ∈ I.forcedSet P) : η ∈ P := by
      rcases hforced with h | ⟨ζ, hζ, hζbranch, i, heq⟩
      · exact h
      · have hlt := hfinite ζ hζbranch i 0
        rw [← heq, hη] at hlt
        exact (lt_irrefl _ hlt).elim
    let d : I.Node → Set (Ordinal.{u}) :=
      fun z ↦ if z ∈ I.forcedSet P then ⊤ else ⊥
    have hd : ∀ e ∈ I.presentation.relations, e.Satisfies d := by
      rw [I.algebraData.presentation_relations]
      rintro e ⟨η, hη, i, (rfl | rfl)⟩
      · by_cases ht : η ∈ I.forcedSet P
        · have hz : η.restrict i 0 ∈ I.forcedSet P :=
            Or.inr ⟨η, hbranchP η hη ht, hη, i, rfl⟩
          simp [BooleanEquation.Satisfies, BooleanTerm.eval, d, ht, hz]
        · simp [BooleanEquation.Satisfies, BooleanTerm.eval, d, ht]
      · by_cases ht : η ∈ I.forcedSet P
        · rcases hpair η (hbranchP η hη ht) hη i with h1 | h2
          · simp [BooleanEquation.Satisfies, BooleanTerm.eval, d, ht, h1]
          · simp [BooleanEquation.Satisfies, BooleanTerm.eval, d, ht, h2]
        · simp [BooleanEquation.Satisfies, BooleanTerm.eval, d, ht]
    let f := I.presentation.extend d hd
    have hf (z : I.Node) : f (I.generator z) = d z :=
      I.presentation.extend_generator d hd z
    have hPtop : f (P.inf (fun z ↦ I.generator z)) = ⊤ := by
      rw [map_finset_inf]
      apply top_unique
      apply Finset.le_inf
      intro z hz
      simp only [Function.comp_apply]
      rw [hf]
      exact le_of_eq (ite_eq_left (Or.inl hz)).symm
    have hNtop : f (N.inf (fun z ↦ (I.generator z)ᶜ)) = ⊤ := by
      rw [map_finset_inf]
      apply top_unique
      apply Finset.le_inf
      intro z hz
      simp only [Function.comp_apply]
      rw [map_compl', hf]
      simp [d, hN z hz]
    intro hzero
    have himage : f c = (⊤ : Set (Ordinal.{u})) := by
      change f ((P.inf (fun z ↦ I.generator z)) ⊓
        N.inf (fun z ↦ (I.generator z)ᶜ)) = ⊤
      rw [map_inf, hPtop, hNtop, inf_idem]
    change c = ⊥ at hzero
    rw [hzero, map_bot] at himage
    exact bot_ne_top himage

end Paper
