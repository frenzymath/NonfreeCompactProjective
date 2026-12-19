import Paper.Tree.BranchRestrictions
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.List.OfFn

/-!
# Lengths and equality of branch restrictions

Source: Definition 3.3, p. 11 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Branch restrictions have length `i+1`, distinct choices give distinct nodes,
and equality of two branch restrictions forces equal levels and equal earlier
raw prefixes.

Source: Definition 3.3, p. 11 of `literature/nonfree_tree_algebra_lecture.pdf`;
these observations are used in the proof of Lemma 6.17 on p. 42.

Proof: A branch restriction is a terminal node consisting of the first `i`
triples and the selected scalar from the next triple. Its length is `i+1`.
Injectivity of the order embedding representing that triple distinguishes the
three scalar choices. Equality of terminal nodes equates their lists, hence
their lengths and their levels. Equality of their lists of triples equates
all coordinates before that level, and therefore every shorter raw prefix. -/
theorem Tree.branch_restriction_data {L : Set (Ordinal.{u})} (I : Tree L)
    (η : I.Node) (hη : η.length = Ordinal.omega0) :
    (∀ (i : ℕ) (m : Fin 3), (η.restrict i m).length = ((i + 1 : ℕ) : Ordinal.{u})) ∧
    (∀ (i : ℕ) (m n : Fin 3), m ≠ n → η.restrict i m ≠ η.restrict i n) ∧
    (∀ (ζ : I.Node), ζ.length = Ordinal.omega0 →
      ∀ (i j : ℕ) (m n : Fin 3), η.restrict i m = ζ.restrict j n →
        i = j ∧ ∀ k : ℕ, k ≤ i → η.rawPrefix k = ζ.rawPrefix k) := by
  rcases η with ⟨η, hηmem⟩
  cases η with
  | root => exact (ne_of_lt Ordinal.omega0_pos hη).elim
  | terminal ts a =>
    exact (ne_of_lt (Ordinal.natCast_lt_omega0 (ts.length + 1)) hη).elim
  | branch a =>
    refine ⟨?_, ?_, ?_⟩
    · intro i m
      simp [Tree.Node.restrict, Tree.Node.length, RawNode.restrict, RawNode.length]
    · intro i m n hmn heq
      have hinj := (I.branch_restriction_properties
        ⟨RawNode.branch a, hηmem⟩ rfl).2
      exact hmn (congrArg Prod.snd (hinj (a₁ := (i, m)) (a₂ := (i, n)) heq))
    · rintro ⟨ζ, hζmem⟩ hζ i j m n heq
      cases ζ with
      | root => exact (ne_of_lt Ordinal.omega0_pos hζ).elim
      | terminal ts c =>
        exact (ne_of_lt (Ordinal.natCast_lt_omega0 (ts.length + 1)) hζ).elim
      | branch b =>
        have hp := (RawNode.terminal.inj (congrArg Subtype.val heq)).1
        have hij : i = j := by
          have hl := congrArg List.length hp
          simpa only [List.length_ofFn] using hl
        subst j
        refine ⟨rfl, ?_⟩
        intro k hk
        have hfn := List.ofFn_injective hp
        apply congrArg List.ofFn
        funext l
        have hl := congrFun hfn ⟨l.val, lt_of_lt_of_le l.isLt hk⟩
        exact congrArg (fun t : Triple L ↦ (some (Sum.inl t) : RawEntry L)) hl

end Paper
