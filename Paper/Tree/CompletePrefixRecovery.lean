import Paper.Tree.PrefixEntryExt
import Paper.Tree.ScalarEntryShape

/-!
# A terminal's complete tagged sequence determines it already at any cutoff

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- A terminal's complete tagged sequence determines it already at any cutoff
beyond its scalar. Source: the short-value prefix check in Lemma 4.14, p. 30.

Proof: equality at the scalar position makes the other node a terminal of the
same triple count and scalar. Equality at each earlier position identifies its
triple entries, hence its triple list. -/
theorem RawNode.eq_of_rawPrefix_eq_of_length_le {L : Set (Ordinal.{u})}
    {v w : RawNode L} (hv0 : v ≠ .root) (i : ℕ) (hv : v.length ≤ (i : Ordinal.{u}))
    (he : v.rawPrefix i = w.rawPrefix i) : v = w := by
  cases v with
  | root => exact (hv0 rfl).elim
  | terminal ts a =>
      have hti : ts.length < i := by
        have : ts.length + 1 ≤ i := by
          change ((ts.length + 1 : ℕ) : Ordinal.{u}) ≤ (i : Ordinal.{u}) at hv
          exact_mod_cast hv
        omega
      have he' := (RawNode.rawPrefix_eq_iff _ _ i).mp he
      have hscalar : w.entry ts.length = some (Sum.inr a) := by
        rw [← he' ts.length hti]
        simp [entry]
      obtain ⟨us, hus, rfl⟩ := (RawNode.entry_scalar_iff w ts.length a).mp hscalar
      have hts : ts = us := by
        apply List.ext_getElem (by omega)
        intro j hj hj'
        have hj'': j < i := by omega
        have hh := he' j hj''
        simpa [entry, hj, hj'] using hh
      rw [hts]
  | branch f => exact ((Ordinal.natCast_lt_omega0 i).not_ge hv).elim

end Paper
