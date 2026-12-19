import Paper.Tree.Language
import Paper.Tree.TerminalPrefix
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Sibling order on two terminal nodes is equality of triple lists and order of

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- Sibling order on two terminal nodes is equality of triple lists and order of
final scalars. Source: Definition 3.5, p. 12, and Lemma 4.14, p. 29.

Proof: equal positive finite lengths recover the two triple counts and the sibling
level. At that level, raw-prefix equality is equality of the mapped triple lists,
so injectivity of the entry tagging recovers their equality. The two final-entry
witnesses are then the actual final scalars. Conversely these data witness sibling
order at the common triple-list length. -/
theorem Tree.Node.siblingLess_terminal_iff {L : Set (Ordinal.{u})} {I : Tree L}
    {v w : I.Node} {ts us : List (Triple L)} {a b : Scalar L}
    (hv : v.val = .terminal ts a) (hw : w.val = .terminal us b) :
    v.SiblingLess w ↔ ts = us ∧ a < b := by
  constructor
  · rintro ⟨n, hn, hn', hp, c, d, hc, hd, hcd⟩
    have ht : ts.length = n := by
      have he : (ts.length + 1 : ℕ) = n + 1 := by
        apply Nat.cast_injective (R := Ordinal.{u})
        change v.val.length = _ at hn
        rw [hv] at hn
        exact hn
      omega
    have hu : us.length = n := by
      have he : (us.length + 1 : ℕ) = n + 1 := by
        apply Nat.cast_injective (R := Ordinal.{u})
        change w.val.length = _ at hn'
        rw [hw] at hn'
        exact hn'
      omega
    have hpv : v.rawPrefix n = ts.map (fun t ↦ (some (Sum.inl t) : RawEntry L)) := by
      rw [← ht]
      rw [Tree.Node.rawPrefix, hv, RawNode.rawPrefix_terminal_length]
    have hpw : w.rawPrefix n = us.map (fun t ↦ (some (Sum.inl t) : RawEntry L)) := by
      rw [← hu]
      rw [Tree.Node.rawPrefix, hw, RawNode.rawPrefix_terminal_length]
    have hp' := hpv.symm.trans (hp.trans hpw)
    have htu : ts = us := (List.map_injective_iff.mpr (by
      intro x y hxy
      exact Sum.inl.inj (Option.some.inj hxy))) hp'
    have hac : a = c := by
      simpa [Tree.Node.entry, hv, RawNode.entry, ht] using hc
    have hbd : b = d := by
      simpa [Tree.Node.entry, hw, RawNode.entry, hu] using hd
    exact ⟨htu, hac ▸ hbd ▸ hcd⟩
  · rintro ⟨rfl, hab⟩
    refine ⟨ts.length, ?_, ?_, ?_, a, b, ?_, ?_, hab⟩
    · simp only [Tree.Node.length, hv, RawNode.length]
    · simp only [Tree.Node.length, hw, RawNode.length]
    · simp only [Tree.Node.rawPrefix, hv, hw, RawNode.rawPrefix_terminal_length]
    · simp [Tree.Node.entry, hv, RawNode.entry]
    · simp [Tree.Node.entry, hw, RawNode.entry]

end Paper
