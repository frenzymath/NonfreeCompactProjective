import Paper.Tree.RestrictionComposition

/-!
# Inside normalized values occur no later than the exit

Source: Lemma 4.14, pp. 29–30, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- Once one restriction at k is outside a restriction-closed set, every inside
normalized value of the starting node is a restriction at an index at most k.
Source: the equality check of Lemma 4.14, pp. 29–30, and the restriction
composition identity of Definition 3.6, p. 13.

Proof: the starting node is outside. If a restriction at i>k were inside, its
restriction at k with the exiting choice would be inside by closure. Composition
identifies this restriction with the exiting restriction of the starting node,
a contradiction. No support representation or first-exit minimality is needed. -/
theorem inside_normalized_value_before_exit {L : Set (Ordinal.{u})} {I : Paper.Tree L}
    (K : Set I.Node)
    (hK : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K)
    (w : I.Node) (hw : w ∉ K) (k : ℕ)
    (hexit : ∃ m : Fin 3, w.restrict k m ∉ K)
    (s : I.Node) (hs : s = w ∨ ∃ i m, s = w.restrict i m) (hsK : s ∈ K) :
    ∃ i ≤ k, ∃ m : Fin 3, s = w.restrict i m := by
  rcases hs with rfl | ⟨i, m, rfl⟩
  · exact (hw hsK).elim
  · refine ⟨i, ?_, m, rfl⟩
    by_contra hi
    have hki : k < i := Nat.lt_of_not_ge hi
    obtain ⟨n, hn⟩ := hexit
    have he := (restriction_composition I).1 w k i n m
    rw [ite_eq_left hki] at he
    exact hn (he ▸ hK _ hsK k n)

end Paper.Tree
