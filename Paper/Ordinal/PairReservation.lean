import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Reserved turns for pairs of ordinals

Source: `literature/nonfree_tree_algebra_lecture.pdf`, p. 60, the scheduling argument
immediately before Definition 8.7.

The cardinal `κ` is represented by its initial ordinal `κ.ord`. The type `Set.Iio κ.ord`
consists of the ordinals strictly below it, with their inherited ordinal order. A single
embedding reserves a distinct turn for every possible pair of stage and local index;
its existence is independent of any insertion chain.
-/

universe u

namespace Paper

/-- For an uncountable cardinal, distinct pairs of ordinals below its initial ordinal can
be assigned distinct turns below that ordinal, each at least the pair's first coordinate.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, p. 60, the paragraph preceding
Definition 8.7 that reserves turns before the insertion chain is constructed.

Proof: Write `L` for the ordinals below `κ.ord`. Since `κ` is infinite,
`Cardinal.mul_eq_self` gives a bijection enumerating `L × L` in order type `κ.ord`.
Fix this enumeration before making any choices associated with an insertion chain.

Recursively at position `δ < κ.ord`, write the enumerated pair as `(β, ξ)`. The outputs
already chosen are an image of the ordinals below `δ`; their cardinality is therefore
at most `δ.card`, which is strictly less than `κ` because `κ.ord` is initial.
The eligible tail of ordinals `γ` with `β ≤ γ < κ.ord` has cardinality `κ`. Indeed, the
complementary initial segment has cardinality `β.card < κ`. If the tail also had size
less than `κ`, their union would have size less than `κ`, since a sum of two cardinals
below an infinite cardinal is still below it. This contradicts the cardinality of `L`.
Consequently the eligible tail is not exhausted by the previous outputs. Choose its
least unused ordinal as the output at position `δ`. Transfinite recursion makes these
choices at all positions below `κ.ord`; it requires no regularity assumption.

Send each pair to the output at its unique enumeration position. Two different
positions have different outputs by construction, so this gives the displayed
embedding. Every chosen output is in the eligible tail, giving the lower bound.
Both coordinates and the output lie in `Set.Iio κ.ord`, so every reserved turn is
strictly below `κ.ord`. No chain occurs among the parameters, so the same embedding
can be fixed before any chain is built. Infinitude alone would suffice, but the
uncountability hypothesis retains the setup of the paper.
-/
theorem exists_pair_reservation {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) :
    ∃ τ : (Set.Iio κ.ord × Set.Iio κ.ord) ↪ Set.Iio κ.ord,
      ∀ β ξ : Set.Iio κ.ord, β ≤ τ (β, ξ) := by
  classical
  let L := κ.ord.ToType
  have hL : Cardinal.mk L = κ := Cardinal.mk_ord_toType κ
  have hsmall (i : L) : Cardinal.mk (Set.Iio i) < κ := by
    simpa only [hL] using Cardinal.mk_Iio_lt i (by
      rw [hL]
      exact (Ordinal.type_toType κ.ord).symm)
  obtain ⟨e⟩ : Nonempty (L ≃ L × L) := Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, hL, Cardinal.lift_id, Cardinal.mul_eq_self hκ.le])
  have fresh (i : L) (g : Set.Iio i → L) :
      ∃ y : L, (e i).1 ≤ y ∧ ∀ j : Set.Iio i, y ≠ g j := by
    let S : Set L := Set.Iio (e i).1 ∪ Set.range g
    have hS : Cardinal.mk S < Cardinal.mk L := by
      rw [hL]
      exact (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hκ.le (hsmall _) (Cardinal.mk_range_le.trans_lt (hsmall i)))
    obtain ⟨y, hy⟩ : (Set.univ \ S).Nonempty :=
      Cardinal.sdiff_nonempty_of_mk_lt_mk (by simpa only [Cardinal.mk_univ] using hS)
    refine ⟨y, le_of_not_gt (fun h ↦ hy.2 (Or.inl h)), ?_⟩
    exact fun j h ↦ hy.2 (Or.inr ⟨j, h.symm⟩)
  let F (i : L) (g : ∀ j : L, j < i → L) : L :=
    (fresh i (fun j ↦ g j.1 j.2)).choose
  let f : L → L := WellFounded.fix wellFounded_lt F
  have hf (i : L) : (e i).1 ≤ f i ∧ ∀ j : L, j < i → f i ≠ f j := by
    have hfix : f i = (fresh i (fun j : Set.Iio i ↦ f j.1)).choose :=
      WellFounded.fix_eq wellFounded_lt F i
    have hi := (fresh i (fun j : Set.Iio i ↦ f j.1)).choose_spec
    rw [← hfix] at hi
    exact ⟨hi.1, fun j hj ↦ hi.2 ⟨j, hj⟩⟩
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hf j).2 i h hij.symm)
    · exact h
    · exact False.elim ((hf i).2 j h hij)
  let σ : (L × L) ↪ L := ⟨fun p ↦ f (e.symm p), hinj.comp e.symm.injective⟩
  have hσ (β ξ : L) : β ≤ σ (β, ξ) := by
    simpa only [σ, Function.Embedding.coeFn_mk, e.apply_symm_apply] using
      (hf (e.symm (β, ξ))).1
  let o : Set.Iio κ.ord ≃o L := Ordinal.ToType.mk
  let τ := ((o.toEquiv.prodCongr o.toEquiv).toEmbedding.trans σ).trans
    o.symm.toEquiv.toEmbedding
  refine ⟨τ, fun β ξ ↦ ?_⟩
  change β ≤ o.symm (σ (o β, o ξ))
  simpa only [OrderIso.symm_apply_apply] using o.symm.monotone (hσ (o β) (o ξ))

end Paper
