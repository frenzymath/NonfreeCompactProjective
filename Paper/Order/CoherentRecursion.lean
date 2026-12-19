import Mathlib.Order.WellFounded

/-!
# Coherent choice over a well-founded index

Source: the coherent transfinite construction after Lemma 7.10, printed pp. 48--49 of
`literature/nonfree_tree_algebra_lecture.pdf`. This isolates its elementary recursion argument.
-/

universe u v

namespace Paper

/-- If every compatible family on the strict predecessors extends to the current index,
there is one compatible family on all indices. The types of the choices may depend on the
index, and are not assumed inhabited.

Source: the recursion after Lemma 7.10, pp. 48--49. This is an agent-expanded elementary
well-founded-recursion argument. Recurse with values in `Option (A i)`, choosing an extension
when one exists and returning `none` otherwise. Well-founded induction proves the second
branch never occurs: the preceding choices are compatible by the induction hypothesis,
so the extension assumption applies. Extract the resulting choices and their compatibility.
This includes empty predecessor sets and empty index types. -/
theorem exists_coherent_wellFounded_family {I : Type u} [Preorder I] [WellFoundedLT I]
    {A : I → Type v}
    (R : ∀ i j, i < j → A i → A j → Prop)
    (extend : ∀ i (f : ∀ j, j < i → A j),
      (∀ j k (hj : j < i) (hk : k < i) (hjk : j < k),
        R j k hjk (f j hj) (f k hk)) →
      ∃ a, ∀ j (hj : j < i), R j i hj (f j hj) a) :
    ∃ f : ∀ i, A i, ∀ i j (h : i < j), R i j h (f i) (f j) := by
  classical
  let step (i : I) (f : ∀ j, j < i → Option (A j)) : Option (A i) :=
    if h : ∃ a : A i, ∀ j (hj : j < i),
        ∃ b : A j, f j hj = some b ∧ R j i hj b a then
      some h.choose
    else none
  let f : ∀ i, Option (A i) := wellFounded_lt.fix step
  have good : ∀ i, ∃ a : A i, f i = some a ∧
      ∀ j (hj : j < i), ∃ b : A j, f j = some b ∧ R j i hj b a := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let b (j : I) (hj : j < i) : A j := (ih j hj).choose
      have hb (j : I) (hj : j < i) : f j = some (b j hj) := (ih j hj).choose_spec.1
      have hcompat : ∀ j k (hj : j < i) (hk : k < i) (hjk : j < k),
          R j k hjk (b j hj) (b k hk) := by
        intro j k hj hk hjk
        obtain ⟨c, hc, hR⟩ := (ih k hk).choose_spec.2 j hjk
        have heq : c = b j hj := Option.some.inj (hc.symm.trans (hb j hj))
        exact heq ▸ hR
      obtain ⟨a, ha⟩ := extend i b hcompat
      have hex : ∃ a : A i, ∀ j (hj : j < i),
          ∃ c : A j, f j = some c ∧ R j i hj c a :=
        ⟨a, fun j hj ↦ ⟨b j hj, hb j hj, ha j hj⟩⟩
      have hf : f i = some hex.choose := by
        change wellFounded_lt.fix step i = _
        rw [WellFounded.fix_eq]
        change (if h : ∃ a : A i, ∀ j (hj : j < i),
          ∃ c : A j, f j = some c ∧ R j i hj c a then some h.choose else none) = _
        rw [dite_eq_left hex]
      exact ⟨hex.choose, hf, hex.choose_spec⟩
  refine ⟨fun i ↦ (good i).choose, ?_⟩
  intro i j hij
  obtain ⟨b, hb, hR⟩ := (good j).choose_spec.2 i hij
  have heq : b = (good i).choose :=
    Option.some.inj (hb.symm.trans (good i).choose_spec.1)
  simpa only [heq] using hR

end Paper
