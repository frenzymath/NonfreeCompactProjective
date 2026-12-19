import Paper.Tree.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn

/-!
# A common cutoff for a finite set of tree nodes

Source: the preparation paragraph following Definition 6.15, p. 41 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A finite set of nodes has a positive common bound for finite lengths and
for separating distinct branches by their raw prefixes.

Source: the preparation paragraph after Definition 6.15, p. 41 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Each finite node has a natural length. Each pair of distinct branches
differs at some natural coordinate, so their prefixes are distinct at every
length exceeding that coordinate. Take the maximum of 1, the finitely many
finite lengths, and these finitely many branch-pair separation bounds. This
also covers the empty set and sets with fewer than two branches. -/
theorem Tree.exists_preparation_cutoff {L : Set (Ordinal.{u})} (I : Tree L)
    (S : Finset I.Node) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ v ∈ S, v.length < Ordinal.omega0 → v.length ≤ (k : Ordinal.{u})) ∧
      (∀ η ∈ S, η.length = Ordinal.omega0 →
        ∀ ζ ∈ S, ζ.length = Ordinal.omega0 →
          η ≠ ζ → η.rawPrefix k ≠ ζ.rawPrefix k) := by
  classical
  have hlength : ∀ v : I.Node, ∃ n : ℕ, ∀ k : ℕ, n ≤ k →
      v.length < Ordinal.omega0 → v.length ≤ (k : Ordinal.{u}) := by
    rintro ⟨v, hv⟩
    cases v with
    | root => exact ⟨0, by simp [Tree.Node.length, RawNode.length]⟩
    | terminal ts a =>
      refine ⟨ts.length + 1, ?_⟩
      intro k hk _
      change ((ts.length + 1 : ℕ) : Ordinal.{u}) ≤ (k : Ordinal.{u})
      exact_mod_cast hk
    | branch ts => exact ⟨0, by simp [Tree.Node.length, RawNode.length]⟩
  have hseparate : ∀ η ζ : I.Node, ∃ n : ℕ, ∀ k : ℕ, n ≤ k →
      η.length = Ordinal.omega0 → ζ.length = Ordinal.omega0 →
      η ≠ ζ → η.rawPrefix k ≠ ζ.rawPrefix k := by
    intro η ζ
    by_cases hη : η.length = Ordinal.omega0
    · by_cases hζ : ζ.length = Ordinal.omega0
      · by_cases hne : η = ζ
        · exact ⟨0, by simp [hne]⟩
        · rcases η with ⟨η, hηmem⟩
          rcases ζ with ⟨ζ, hζmem⟩
          cases η with
          | root => exact (ne_of_lt Ordinal.omega0_pos hη).elim
          | terminal ts a =>
            exact (ne_of_lt (Ordinal.natCast_lt_omega0 (ts.length + 1)) hη).elim
          | branch a =>
            cases ζ with
            | root => exact (ne_of_lt Ordinal.omega0_pos hζ).elim
            | terminal ts c =>
              exact (ne_of_lt (Ordinal.natCast_lt_omega0 (ts.length + 1)) hζ).elim
            | branch b =>
              have hab : a ≠ b := by
                intro h
                apply hne
                subst b
                rfl
              obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
              refine ⟨i + 1, ?_⟩
              intro k hk _ _ _ heq
              have hfn := List.ofFn_injective heq
              have he := congrFun hfn ⟨i, by omega⟩
              exact hi (by simpa using he)
      · exact ⟨0, by simp [hζ]⟩
    · exact ⟨0, by simp [hη]⟩
  choose n hn using hlength
  choose d hd using hseparate
  let k := max 1 (max (S.sup n) ((S.product S).sup fun p ↦ d p.1 p.2))
  refine ⟨k, le_max_left _ _, ?_, ?_⟩
  · intro v hv hfin
    apply hn v k _ hfin
    have hbound : n v ≤ S.sup n := Finset.le_sup hv
    exact hbound.trans (le_max_of_le_right (le_max_of_le_left le_rfl))
  · intro η hη hηbranch ζ hζ hζbranch hne
    apply hd η ζ k _ hηbranch hζbranch hne
    have hbound : d η ζ ≤ (S.product S).sup (fun p ↦ d p.1 p.2) :=
      Finset.le_sup (f := fun p : I.Node × I.Node ↦ d p.1 p.2)
        (Finset.mem_product.mpr ⟨hη, hζ⟩ : (η, ζ) ∈ S.product S)
    exact hbound.trans (le_max_of_le_right (le_max_of_le_right le_rfl))

end Paper
