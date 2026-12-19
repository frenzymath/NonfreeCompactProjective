import Paper.Tree.RestrictionShape

/-!
# Before a first exit all positions are actual triples, and the exit level is

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- Before a first exit all positions are actual triples, and the exit level is
at or before the final scalar. Every exit restriction therefore has length k+1.
Source: Lemma 4.14, p. 29, “The first exit”.

Proof: if an earlier position were not a triple, restriction there would fix the
outside node and contradict the hypothesis that earlier restrictions lie inside.
The root is excluded by root membership. A terminal with fewer than k triples is
fixed by restriction at its final scalar, again contradicting earlier membership;
thus it has at least k triples and length at least k+1. A branch has length omega,
which is greater than every finite k+1. The restriction length formula now gives
length exactly k+1 for each of the three exit restrictions. -/
theorem firstExit_shape {L : Set (Ordinal.{u})} {I : Tree L}
    (K : Set I.Node) (hroot : I.root ∈ K) (w : I.Node) (hw : w ∉ K)
    (k : ℕ) (hearlier : ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ K) :
    (∀ i < k, ∃ t : Triple L, w.entry i = some (Sum.inl t)) ∧
      ((k + 1 : ℕ) : Ordinal.{u}) ≤ w.length ∧
      ∀ m : Fin 3, (w.restrict k m).length = (k + 1 : ℕ) := by
  have htriples : ∀ i < k, ∃ t : Triple L, w.entry i = some (Sum.inl t) := by
    intro i hi
    by_contra h
    have he := (Node.restrict_eq_self_iff w i 0).mpr h
    exact hw (he ▸ hearlier i hi 0)
  have hlength : ((k + 1 : ℕ) : Ordinal.{u}) ≤ w.length := by
    rcases w with ⟨w, hwI⟩
    cases w with
    | root => exact (hw (by simpa only [Tree.root] using hroot)).elim
    | terminal ts a =>
        have hle : k ≤ ts.length := by
          by_contra h
          have ht := htriples ts.length (Nat.lt_of_not_ge h)
          simp [Node.entry, RawNode.entry] at ht
        change ((k + 1 : ℕ) : Ordinal.{u}) ≤ ((ts.length + 1 : ℕ) : Ordinal.{u})
        exact_mod_cast Nat.add_le_add_right hle 1
    | branch f => exact (Ordinal.natCast_lt_omega0 (k + 1)).le
  exact ⟨htriples, hlength, fun m ↦ by
    rw [Node.restrict_length, min_eq_right hlength]⟩

end Paper.Tree
