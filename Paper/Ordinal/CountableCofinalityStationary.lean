import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Stationarity of the ordinals of countable cofinality

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Example 4.7, final paragraph,
page 24. The source uses the fixed cardinal `lambda`; its argument applies to every
uncountable regular cardinal.

The ambient order is `kappa.ord.ToType`, Mathlib's copy in the same universe of the
ordinals strictly below `kappa.ord`. Its coercion to `Ordinal` is the corresponding
ordinal, so the cofinality predicate below is exactly the paper's predicate.
-/

namespace Paper

universe u

/-- The ordinals of cofinality exactly `aleph_0` form a stationary subset of every
uncountable regular initial ordinal.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Example 4.7, final paragraph,
page 24, with the ambient assumptions of Definition 4.6 on that page.

Proof: Let `C` be any club in `kappa.ord.ToType`. The initial ordinal of an infinite
cardinal has no greatest element. Cofinality of `C` therefore permits a recursive
choice of a strictly increasing sequence `d_0 < d_1 < ...` of elements of `C`.
View these elements as ordinals below `kappa.ord`, and set `delta = sup_n d_n`.
Regularity gives `cof(kappa.ord) = kappa`. Since the sequence has cardinality at most
`aleph_0 < kappa`, the small-family supremum bound gives `delta < kappa.ord`.
Thus `delta` determines an element of the ambient order. The range of the sequence
is nonempty and contained in `C`, and this element is its least upper bound. Club
closure puts it in `C`.

For every `n`, we have `d_n < d_(n+1) <= delta`, so the whole sequence lies strictly
below `delta`. If `a < delta`, some `d_n` is strictly above `a`, since otherwise `a`
would bound the sequence and hence its supremum. The range is consequently a
countable cofinal subset of `delta`, giving `cof(delta) <= aleph_0`. Also `delta > 0`,
because `d_0 < d_1 <= delta`. The empty subset is not cofinal in this nonzero ordinal.
Every nonempty finite subset has a maximum `m < delta`, and some `d_n > m` shows
that subset is not cofinal either. Hence `delta` has no finite cofinal subset, so
`aleph_0 <= cof(delta)`, and equality follows. We have found an element of `C` with
cofinality exactly `aleph_0`. Since `C` was arbitrary, the displayed set is stationary.

The strict uncountability hypothesis excludes `kappa = aleph_0`, where the stratum
is empty. Equality with `aleph_0` excludes zero and all successor ordinals.
-/
theorem countable_cofinality_stationary {kappa : Cardinal.{u}}
    (hregular : kappa.IsRegular) (huncountable : Cardinal.aleph0 < kappa) :
    IsStationary {delta : kappa.ord.ToType | (delta : Ordinal.{u}).cof = Cardinal.aleph0} := by
  classical
  have : Nonempty kappa.ord.ToType := Cardinal.nonempty_ord_toType hregular.ne_zero
  have : NoMaxOrder kappa.ord.ToType := Cardinal.noMaxOrder hregular.aleph0_le
  intro C hC
  have : Nonempty C := hC.nonempty.to_subtype
  have : NoMaxOrder C := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y, hxy⟩ := exists_gt x.val
    obtain ⟨z, hz, hyz⟩ := hC.isCofinal y
    exact ⟨⟨z, hz⟩, hxy.trans_le hyz⟩
  obtain ⟨g, hg⟩ := Nat.exists_strictMono C
  let d : ℕ → Ordinal.{u} := fun n ↦ ((g n).val : Ordinal.{u})
  have hd : StrictMono d := by
    intro i j hij
    exact Ordinal.ToType.mk.symm.strictMono (hg hij)
  have hbound : (⨆ n, d n) < kappa.ord := by
    apply Ordinal.lift_iSup_lt_of_lt_cof
    · simpa [hregular.cof_ord] using huncountable
    · exact fun n ↦ (g n).val.toOrd.prop
  have hcof : (⨆ n, d n).cof = Cardinal.aleph0 := by
    simpa using Ordinal.lift_cof_iSup hd
  let delta : kappa.ord.ToType := Ordinal.ToType.mk ⟨⨆ n, d n, hbound⟩
  have hdelta : (delta : Ordinal.{u}) = ⨆ n, d n := by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨_, hbound⟩)).val = _
    simp
  have hle (x y : kappa.ord.ToType) :
      (x : Ordinal.{u}) ≤ (y : Ordinal.{u}) ↔ x ≤ y :=
    Ordinal.ToType.mk.symm.le_iff_le
  refine ⟨delta, ?_, ?_⟩
  · change (delta : Ordinal.{u}).cof = Cardinal.aleph0
    rw [hdelta]
    exact hcof
  · apply hC.isLUB_mem (t := Set.range fun n ↦ (g n).val)
    · rintro _ ⟨n, rfl⟩
      exact (g n).prop
    · exact Set.range_nonempty _
    · constructor
      · rintro _ ⟨n, rfl⟩
        apply (hle _ _).mp
        rw [hdelta]
        exact Ordinal.le_iSup d n
      · intro b hb
        apply (hle _ _).mp
        rw [hdelta]
        exact Ordinal.iSup_le fun n ↦ (hle _ _).mpr (hb (Set.mem_range_self n))

end Paper
