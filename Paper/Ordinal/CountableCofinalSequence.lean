import Paper.Ordinal.BoundsCofinality

/-!
# Countable increasing cofinal sequences

Example 4.3 of `literature/nonfree_tree_algebra_lecture.pdf`, printed page 23.
The result records the standard regularization of a countable cofinal subset of an
ordinal of cofinality `aleph0`.
-/

namespace Paper

universe u

noncomputable section

/-- An ordinal of cofinality `aleph0` admits a strictly increasing cofinal sequence
whose ordinal supremum is the ordinal itself, and is a nonzero limit ordinal.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Example 4.3, page 23.

Proof: Choose a countable cofinal subset and enumerate it as `h n`. Since a
successor ordinal has a singleton cofinal subset, the hypothesis on cofinality
implies that `δ` is a nonzero limit ordinal. Recursively choose `c 0` above
`h 0`, and choose `c (n+1)` above both `h (n+1)` and `c n`; limitness keeps
these choices below `δ`, and makes `c` strictly increasing. For every
`a < δ`, cofinality gives an `n` with `a ≤ h n ≤ c n`, so the range of `c`
is cofinal. The same inequalities show that no ordinal below `δ` bounds the
range, while every value is below `δ`; hence its ordinal supremum is `δ`.
The final conjunct is the formal `Order.IsSuccLimit` predicate, expressing
that `δ` is nonzero and has no predecessor-successor form.
-/
theorem countable_cofinal_sequence {δ : Ordinal.{u}}
    (hδ : cofinality δ = Cardinal.aleph0) :
    ∃ c : ℕ → δ.ToType,
      StrictMono c ∧
      IsCofinalIn δ (Set.range c) ∧
      (⨆ n : ℕ, (c n : Ordinal)) = δ ∧
      Order.IsSuccLimit δ := by
  have hlim : Order.IsSuccLimit δ := by
    rw [← Ordinal.one_lt_cof_iff]
    change 1 < cofinality δ
    rw [hδ]
    exact Cardinal.one_lt_aleph0
  let _ : Nonempty δ.ToType := Ordinal.nonempty_toType_iff.mpr hlim.ne_zero
  let _ : NoMaxOrder δ.ToType :=
    (Ordinal.isSuccPrelimit_type_lt_iff (α := δ.ToType)).mp
      (by simpa only [Ordinal.type_toType] using hlim.isSuccPrelimit)
  obtain ⟨s, hs, hs_card⟩ := Order.exists_cof_eq δ.ToType
  have hs_count : s.Countable := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [hs_card, Ordinal.cof_toType]
    exact (show cofinality δ ≤ Cardinal.aleph0 by rw [hδ])
  have hs_nonempty : s.Nonempty := hs.nonempty
  obtain ⟨h, hh⟩ := hs_count.exists_eq_range hs_nonempty
  let c : ℕ → δ.ToType := Nat.rec (h 0) (fun n prev ↦ Order.succ (max prev (h (n + 1))))
  have hc_step : ∀ n, c n < c (n + 1) := by
    intro n
    change c n < Order.succ (max (c n) (h (n + 1)))
    exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ hc_step
  have hh_le : ∀ n, h n ≤ c n := by
    intro n
    induction n with
    | zero => simp [c]
    | succ n ih =>
      change h (n + 1) ≤ Order.succ (max (c n) (h (n + 1)))
      exact (le_max_right _ _).trans (Order.le_succ _)
  have hc_cofinal : IsCofinalIn δ (Set.range c) := by
    rw [hh] at hs
    intro a
    obtain ⟨x, hx, hax⟩ := hs a
    obtain ⟨n, rfl⟩ := hx
    refine ⟨c n, ⟨n, rfl⟩, hax.trans (hh_le n)⟩
  refine ⟨c, hc_strict, hc_cofinal, ?_, hlim⟩
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact (Ordinal.ToType.toOrd (c n)).property.le
  · apply le_of_forall_lt
    intro a ha
    let aa : δ.ToType := Ordinal.ToType.mk ⟨a, ha⟩
    obtain ⟨_, ⟨n, rfl⟩, han⟩ := hc_cofinal aa
    have han' : (Ordinal.ToType.mk ⟨a, ha⟩ : δ.ToType) ≤ c n := han
    have han'' : a ≤ (Ordinal.ToType.toOrd (c n)).1 := by
      rw [← (Ordinal.ToType.mk (o := δ)).apply_symm_apply (c n)] at han'
      apply (Ordinal.ToType.mk (o := δ)).le_iff_le.mp at han'
      exact han'
    have hstepSubtype :=
      (Ordinal.ToType.mk (o := δ)).symm.lt_iff_lt.mpr (hc_step n)
    have hstep : (Ordinal.ToType.toOrd (c n)).1 <
        (Ordinal.ToType.toOrd (c (n + 1))).1 := by
      change (Ordinal.ToType.toOrd (c n)).1 <
        (Ordinal.ToType.toOrd (c (n + 1))).1 at hstepSubtype
      exact hstepSubtype
    exact han''.trans_lt
      (hstep.trans_le (Ordinal.le_iSup (fun n ↦ (Ordinal.ToType.toOrd (c n)).1) (n + 1)))

end
end Paper
