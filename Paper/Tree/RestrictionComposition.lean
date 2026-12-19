import Paper.Tree.Basic

/-!
# Composition and normalization of total tree restrictions

Source: the displayed identity and its explanation following Definition 3.6, page 13,
of `literature/nonfree_tree_algebra_lecture.pdf`; the root convention is in
Definition 3.3, page 11.

A finite list of pairs `(i, m)` represents a string of unary restrictions. We evaluate
it with `List.foldr`, so the head pair specifies the outermost restriction and the
empty list evaluates to the starting node. No new term syntax is needed here.
-/

namespace Paper

universe u

/-- Total restrictions compose to the restriction with the smaller index; equal indices
retain the inner choice. Every finite string evaluates to its starting node or one
restriction of that node, and every restriction fixes the root.

Source: the displayed composition formula and the following explanation after
Definition 3.6, page 13, of `literature/nonfree_tree_algebra_lecture.pdf`; root fixation
uses the total restriction convention of Definition 3.3, page 11.

Proof: First check equality of underlying raw nodes; equality in the tree subtype then
follows by proof irrelevance. If `i < j` and position `i` is a triple, restricting at `j`
leaves that triple and the preceding `i` triples unchanged, whether it actually truncates
the node or fixes it. Restricting the result at `i` therefore gives exactly the direct
restriction at `i`, with the same choice `m`. If position `i` is a scalar or missing,
the node ends at or before that position, so position `j` is missing and both
restrictions fix the node.

If `j ≤ i` and position `j` is a triple, the inner restriction produces a terminal
node with `j` preceding triples and the chosen scalar at position `j`. The outer
restriction sees that scalar when `i = j` and a missing position when `j < i`, so it
fixes the inner result. If position `j` is already scalar or missing, the inner
restriction fixes a node ending at or before `j`; the outer restriction also fixes it.
This proves the first clause, including the equal-index case with different choices.

For the second clause, induct on the list of restrictions. The empty list gives the
starting node. For a head pair `(i, m)`, the tail's value is either the starting node
or a restriction of it. In the first case choose `(i, m)` as the single restriction.
In the second case use the first clause: according to the comparison of the two
indices, the value is the head restriction or the tail's single restriction of the
starting node. Finally the root has no triple at any position, so its total restriction
is the root by the defining equation. The same observation inductively fixes the root
under every finite string. None of these arguments assumes that the label set is
nonempty or that either restriction changes its input.
-/
theorem Tree.restriction_composition {L : Set (Ordinal.{u})} (I : Tree L) :
    (∀ (v : I.Node) (i j : ℕ) (m s : Fin 3),
      (v.restrict j s).restrict i m =
        if i < j then v.restrict i m else v.restrict j s) ∧
    (∀ (v : I.Node) (rs : List (ℕ × Fin 3)),
      rs.foldr (fun r (w : I.Node) ↦ w.restrict r.1 r.2) v = v ∨
        ∃ (i : ℕ) (m : Fin 3),
          rs.foldr (fun r (w : I.Node) ↦ w.restrict r.1 r.2) v = v.restrict i m) ∧
    (∀ (i : ℕ) (m : Fin 3), (I.root.restrict i m) = I.root) := by
  have hcomp : ∀ (v : I.Node) (i j : ℕ) (m s : Fin 3),
      (v.restrict j s).restrict i m =
        if i < j then v.restrict i m else v.restrict j s := by
    intro v i j m s
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      apply Subtype.ext
      change (v.val.restrict j s).restrict i m = v.val.restrict i m
      rcases v with ⟨v, hv⟩
      cases v with
      | root => rfl
      | terminal ts a =>
          by_cases hj : j < ts.length
          · have hi : i < ts.length := hij.trans hj
            have htake : i < (ts.take j).length := by
              simpa only [List.length_take, Nat.lt_min] using And.intro hij hi
            simp only [RawNode.restrict, dite_eq_left hj, dite_eq_left htake, dite_eq_left hi,
              List.take_take, Nat.min_eq_left hij.le, List.get_eq_getElem, List.getElem_take]
          · simp only [RawNode.restrict, dite_eq_right hj]
      | branch f =>
          have hi : i < (List.ofFn (fun k : Fin j ↦ f k)).length := by
            simpa only [List.length_ofFn] using hij
          simp only [RawNode.restrict, dite_eq_left hi, List.get_eq_getElem, List.getElem_ofFn]
          congr 1
          apply List.ext_getElem
          · simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hij.le]
          · intro k hk hk'
            simp only [List.getElem_take, List.getElem_ofFn]
    · simp only [ite_eq_right hij]
      apply Subtype.ext
      change (v.val.restrict j s).restrict i m = v.val.restrict j s
      rcases v with ⟨v, hv⟩
      cases v with
      | root => rfl
      | terminal ts a =>
          by_cases hj : j < ts.length
          · have hi : ¬ i < (ts.take j).length :=
              Nat.not_lt_of_ge ((List.length_take_le j ts).trans (Nat.le_of_not_gt hij))
            simp only [RawNode.restrict, dite_eq_left hj, dite_eq_right hi]
          · have hi : ¬ i < ts.length :=
              Nat.not_lt_of_ge ((Nat.le_of_not_gt hj).trans (Nat.le_of_not_gt hij))
            simp only [RawNode.restrict, dite_eq_right hj, dite_eq_right hi]
      | branch f =>
          have hi : ¬ i < (List.ofFn (fun k : Fin j ↦ f k)).length := by
            simpa only [List.length_ofFn] using hij
          simp only [RawNode.restrict, dite_eq_right hi]
  refine ⟨hcomp, ?_, ?_⟩
  · intro v rs
    induction rs with
    | nil => exact Or.inl rfl
    | cons r rs ih =>
        rcases ih with h | ⟨j, s, h⟩
        · exact Or.inr ⟨r.1, r.2, by simp only [List.foldr_cons, h]⟩
        · refine Or.inr ?_
          by_cases hij : r.1 < j
          · exact ⟨r.1, r.2, by
              simpa only [List.foldr_cons, h, ite_eq_left hij] using hcomp v r.1 j r.2 s⟩
          · exact ⟨j, s, by
              simpa only [List.foldr_cons, h, ite_eq_right hij] using hcomp v r.1 j r.2 s⟩
  · intro i m
    rfl

end Paper
