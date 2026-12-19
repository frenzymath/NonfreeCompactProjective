import Paper.Tree.SiblingCutRecord
import Paper.Tree.SiblingToTerminal
import Paper.Tree.SiblingOrderTrans

/-!
# In a common sibling fibre, equal records determine equality and both sibling

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- In a common sibling fibre, equal records determine equality and both sibling
comparisons with every cut node. Source: Lemma 4.14, p. 30.

Proof: case zero identifies both nodes with the common parameter. In case one,
minimality gives r<y exactly when y=d or d<y, in both records. Within their common
fibre neither r equals a cut node, so trichotomy makes y<r the negation of r<y;
outside the fibre both reverse comparisons are false. In case two no cut node
is above either node, and the same fibre/trichotomy argument decides the reverse
comparison. No membership or interval-convexity assumption on the cut is used. -/
theorem SiblingCutRecord.comparisons
    {L : Set (Ordinal.{u})} {I : Tree L} {K : Set I.Node}
    {r r' : I.Node} {c : Fin 3} {p : Option K}
    {ts : List (Triple L)} {a a' : Scalar L}
    (hr : r.val = .terminal ts a) (hr' : r'.val = .terminal ts a')
    (h : SiblingCutRecord K r c p) (h' : SiblingCutRecord K r' c p) (y : K) :
    (r = y.val ↔ r' = y.val) ∧ (y.val.SiblingLess r ↔ y.val.SiblingLess r') ∧
      (r.SiblingLess y.val ↔ r'.SiblingLess y.val) := by
  have reverse_of_right (hn : r ∉ K) (hn' : r' ∉ K)
      (he : r.SiblingLess y.val ↔ r'.SiblingLess y.val) :
      y.val.SiblingLess r ↔ y.val.SiblingLess r' := by
    by_cases hf : ∃ b : Scalar L, y.val.val = .terminal ts b
    · obtain ⟨b, hb⟩ := hf
      have hab : a ≠ b := by
        intro hab
        have hry : r = y.val := Subtype.ext (by rw [hr, hb, hab])
        exact hn (hry ▸ y.property)
      have ha'b : a' ≠ b := by
        intro hab
        have hry : r' = y.val := Subtype.ext (by rw [hr', hb, hab])
        exact hn' (hry ▸ y.property)
      have he' : a < b ↔ a' < b := by
        simpa only [Node.siblingLess_terminal_iff hr hb,
          Node.siblingLess_terminal_iff hr' hb, and_self, true_and] using he
      rw [Node.siblingLess_terminal_iff hb hr, Node.siblingLess_terminal_iff hb hr']
      simp only [true_and]
      have hl : b < a ↔ ¬ a < b :=
        ⟨not_lt_of_gt, fun hn ↦ lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hab)⟩
      have hl' : b < a' ↔ ¬ a' < b :=
        ⟨not_lt_of_gt, fun hn ↦ lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm ha'b)⟩
      exact hl.trans ((not_congr he').trans hl'.symm)
    · constructor
      · intro hy
        obtain ⟨b, hb, _⟩ := r.siblingLess_to_terminal hr hy
        exact (hf ⟨b, hb⟩).elim
      · intro hy
        obtain ⟨b, hb, _⟩ := r'.siblingLess_to_terminal hr' hy
        exact (hf ⟨b, hb⟩).elim
  have eq_false {x : I.Node} (hx : x ∉ K) : x ≠ y.val :=
    fun he ↦ hx (he ▸ y.property)
  rcases h with ⟨hc, hx, hp⟩ | ⟨hc, hx, d, hp, hd, hmin⟩ | ⟨hc, hp, hx, hmax⟩
  · rcases h' with ⟨hc', hx', hp'⟩ | ⟨hc', _⟩ | ⟨hc', _⟩
    · have he : r = r' := congrArg Subtype.val (Option.some.inj (hp.symm.trans hp'))
      subst r'
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · omega
    · omega
  · rcases h' with ⟨hc', _⟩ | ⟨hc', hx', d', hp', hd', hmin'⟩ | ⟨hc', _⟩
    · omega
    · have he : d = d' := Option.some.inj (hp.symm.trans hp')
      subst d'
      have hright : r.SiblingLess y.val ↔ r'.SiblingLess y.val := by
        constructor
        · intro hy
          rcases hmin y hy with rfl | hy
          · exact hd'
          · exact Node.siblingLess_trans hd' hy
        · intro hy
          rcases hmin' y hy with rfl | hy
          · exact hd
          · exact Node.siblingLess_trans hd hy
      exact ⟨iff_of_false (eq_false hx) (eq_false hx'),
        reverse_of_right hx hx' hright, hright⟩
    · omega
  · rcases h' with ⟨hc', _⟩ | ⟨hc', _⟩ | ⟨hc', hp', hx', hmax'⟩
    · omega
    · omega
    · have hright := iff_of_false (hmax y) (hmax' y)
      exact ⟨iff_of_false (eq_false hx) (eq_false hx'),
        reverse_of_right hx hx' hright, hright⟩

end Paper.Tree
