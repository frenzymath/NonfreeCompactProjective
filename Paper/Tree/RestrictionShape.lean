import Paper.Tree.Language
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Length and fixed points of restrictions

Source: Definition 3.3, p. 11, and the atomic checks in Lemma 4.14, pp. 29–30,
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree.Node

universe u

/-- Restricting at level `i` caps the length at `i+1`.
Source: Definition 3.3, p. 11.

Proof: at a triple, the result has `i` triples and one scalar. At a scalar or a
missing entry the restriction fixes the node, whose length is already at most `i+1`.
A branch always has a triple at `i`. -/
theorem restrict_length {L : Set (Ordinal.{u})} {I : Tree L} (v : I.Node)
    (i : ℕ) (m : Fin 3) :
    (v.restrict i m).length = min v.length ((i + 1 : ℕ) : Ordinal.{u}) := by
  rcases v with ⟨v, hv⟩
  cases v with
  | root => simp [length, restrict, RawNode.restrict, RawNode.length]
  | terminal ts a =>
      by_cases hi : i < ts.length
      · have hle : ((i + 1 : ℕ) : Ordinal.{u}) ≤ (ts.length + 1 : ℕ) := by
          exact_mod_cast (Nat.add_le_add_right hi.le 1)
        simp only [length, restrict, RawNode.restrict, dite_eq_left hi, RawNode.length,
          List.length_take, Nat.min_eq_left hi.le, min_eq_right hle]
      · have hle : ((ts.length + 1 : ℕ) : Ordinal.{u}) ≤ (i + 1 : ℕ) := by
          exact_mod_cast (Nat.add_le_add_right (Nat.le_of_not_gt hi) 1)
        simp only [length, restrict, RawNode.restrict, dite_eq_right hi, RawNode.length,
          min_eq_left hle]
  | branch f =>
      simp only [length, restrict, RawNode.restrict, RawNode.length, List.length_ofFn,
        min_eq_right (Ordinal.natCast_lt_omega0 (i + 1)).le]

/-- A restriction changes its node exactly at an actual triple.
Source: Definition 3.3, p. 11.

Proof: the root and scalar or missing positions are fixed by definition. At a triple
of a terminal node the new list of triples is strictly shorter, and a restriction of a
branch is terminal, so neither can equal its input. -/
theorem restrict_eq_self_iff {L : Set (Ordinal.{u})} {I : Tree L} (v : I.Node)
    (i : ℕ) (m : Fin 3) :
    v.restrict i m = v ↔ ¬ ∃ t : Triple L, v.entry i = some (Sum.inl t) := by
  rcases v with ⟨v, hv⟩
  rw [Subtype.ext_iff]
  cases v with
  | root => simp [entry, restrict, RawNode.restrict, RawNode.entry]
  | terminal ts a =>
      by_cases hi : i < ts.length
      · have hne : ts.take i ≠ ts := by
          intro h
          have hh := congrArg List.length h
          simp only [List.length_take, Nat.min_eq_left hi.le] at hh
          exact (Nat.ne_of_lt hi) hh
        simp [entry, restrict, RawNode.restrict, RawNode.entry, hi, hne]
      · simp [entry, restrict, RawNode.restrict, RawNode.entry, hi]
  | branch f => simp [entry, restrict, RawNode.restrict, RawNode.entry]

/-- The actual-triple successor predicate can be checked using just restriction and equality.
Source: the successor-test paragraph of Lemma 4.14, pp. 29–30.

Proof: if `x` is the chosen restriction, requiring that it differ from `y` says exactly
that the restriction changes `y`. The preceding fixed-point characterization makes
this equivalent to the actual-triple condition in the definition of successor. -/
theorem isSuccessor_iff {L : Set (Ordinal.{u})} {I : Tree L} (i : ℕ) (m : Fin 3)
    (x y : I.Node) :
    IsSuccessor i m x y ↔ x = y.restrict i m ∧ x ≠ y := by
  classical
  rw [IsSuccessor, and_comm]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, fun he ↦ (restrict_eq_self_iff y i m).mp he h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, not_not.mp (mt (restrict_eq_self_iff y i m).mpr h)⟩

end Paper.Tree.Node
