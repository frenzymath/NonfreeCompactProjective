import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Order.IsNormal

/-!
# Continuous cofinal reindexing

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 7.10,
p. 48, the continuous cofinal sequence of stage indices.
-/

open Order Set

namespace Paper

/-- A nonzero limit ordinal admits a normal cofinal map from its cofinality.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 7.10,
p. 48. This records the continuous cofinal reindexing used there.

Proof: Take a strictly increasing cofinal fundamental sequence `f`. At an index
`i` put `g(i) = sup_{j < i} (f(j) + 1)`. Strict increase of `f` bounds this
supremum by `f(i)`, so it is below the target ordinal. If `i < j`, then
`g(i) ≤ f(i) < f(i)+1 ≤ g(j)`, giving strict increase. At a nonzero limit `i`,
every term `f(j)+1` is below `g(k)` for some `j < k < i`, so `g(i)` is the
least upper bound of the earlier values of `g`. Finally the index ordinal is
an infinite initial ordinal and has no last point. Every `f(i)` is therefore
below some later `g(j)`, proving cofinality.
-/
theorem exists_normal_cofinal_map {δ : Ordinal} (hδ : IsSuccLimit δ) :
    ∃ g : Iio δ.cof.ord → Iio δ, IsNormal g ∧ IsCofinal (range g) := by
  classical
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := δ) rfl
  let p (i : Iio δ.cof.ord) : Ordinal := ⨆ j : Iio i, (f j.1).1 + 1
  have hp (i : Iio δ.cof.ord) : p i ≤ (f i).1 := by
    apply Ordinal.iSup_le
    intro j
    exact Order.add_one_le_iff.mpr (hf.strictMono j.2)
  let g (i : Iio δ.cof.ord) : Iio δ := ⟨p i, (hp i).trans_lt (f i).2⟩
  have hpg {i j : Iio δ.cof.ord} (hij : i < j) : (f i).1 + 1 ≤ p j := by
    exact Ordinal.le_iSup (fun k : Iio j ↦ (f k.1).1 + 1) ⟨i, hij⟩
  have hnormal : IsNormal g := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact (hp i).trans_lt ((lt_add_one _).trans_le (hpg hij))
    · intro i hi a ha
      change p i ≤ a.1
      apply Ordinal.iSup_le
      intro j
      obtain ⟨k, hjk, hki⟩ := hi.lt_iff_nonempty_Ioo.mp j.2
      exact (hpg hjk).trans (ha ⟨k, hki, rfl⟩)
  have hlimit : IsSuccLimit δ.cof.ord :=
    Cardinal.isSuccLimit_ord (Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr hδ))
  refine ⟨g, hnormal, ?_⟩
  intro b
  obtain ⟨_, ⟨i, rfl⟩, hbi⟩ := hf.isCofinal_range b
  obtain ⟨j, hij, hj⟩ := hlimit.lt_iff_nonempty_Ioo.mp i.2
  refine ⟨g ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩, ?_⟩
  exact hbi.trans ((lt_add_one _).trans_le (hpg hij)).le

end Paper
