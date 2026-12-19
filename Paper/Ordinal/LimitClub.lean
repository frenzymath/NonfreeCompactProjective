import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# The club of nonzero limit indices

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 7.10,
p. 48, the club of nonzero limit ordinals.
-/

open Order Set

namespace Paper

/-- The nonzero limit points of a well-order of uncountable cofinality form a club.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 7.10, p. 48.
The paper states this for `ω₁`; the same proof works at uncountable cofinality.

Proof: A supremum of a nonempty set of nonzero limits is a nonzero limit: if
the supremum is in the set use that member, and otherwise the supremum of a
nonempty set with no greatest member is a nonzero limit. Above any index take
a strictly increasing countable sequence. Uncountable cofinality bounds its
range, and its supremum exists by well-ordering. The supremum is not on the
sequence, so is a nonzero limit above the initial index.
-/
theorem isClub_isSuccLimit {I : Type*} [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] (hI : Cardinal.aleph0 < Order.cof I) :
    IsClub {i : I | IsSuccLimit i} := by
  classical
  let := WellFoundedLT.toOrderBot I
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot I
  have : NoMaxOrder I := (noTopOrder_iff_noMaxOrder I).mp
    (Order.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans hI))
  refine ⟨?_, ?_⟩
  · intro s hs hsn _ i hi
    by_cases hmem : i ∈ s
    · exact hs hmem
    · exact hi.isSuccLimit_of_notMem hsn hmem
  · intro i
    obtain ⟨f, hf, hf0⟩ := Nat.exists_strictMono' i
    have hb : BddAbove (range f) := by
      apply not_isCofinal_iff_bddAbove.mp
      intro hcf
      exact hI.not_ge ((Order.cof_le hcf).trans (countable_range f).le_aleph0)
    have hn : (range f).Nonempty := ⟨f 0, mem_range_self 0⟩
    have hnot : sSup (range f) ∉ range f := by
      rintro ⟨n, hn⟩
      have hle := le_csSup hb (mem_range_self (n + 1))
      rw [← hn] at hle
      exact (hf (Nat.lt_succ_self n)).not_ge hle
    refine ⟨sSup (range f), (isLUB_csSup hn hb).isSuccLimit_of_notMem hn hnot, ?_⟩
    simpa [hf0] using le_csSup hb (mem_range_self 0)

end Paper
