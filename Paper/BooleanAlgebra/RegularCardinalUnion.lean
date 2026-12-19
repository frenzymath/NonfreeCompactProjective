import Paper.BooleanAlgebra.CountableDisjointCover
import Paper.BooleanAlgebra.Reduction
import Paper.Ordinal.LimitClub

/-!
# Continuous regular unions at an uncountable regular index order

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 7.10, p. 48.
This isolates the reduction and pressing-down part after continuous cofinal
reindexing. The index type can have the order type of any uncountable regular
cardinal, so no separate greater-than-`ω₁` case is needed by the caller.
-/

universe u v

namespace Paper.BooleanAlgebra

/-- A continuous chain of ccc subalgebras indexed by an uncountable regular
cardinal has a ccc union when every stage is regular in that union.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 7.10, p. 48,
using reductions from Lemma 7.8, p. 47, and pressing down from Lemma 7.9.

Proof: Suppose `M` is an uncountable positive pairwise disjoint subset of `B`.
For every `i`, its intersection with `A i` is countable, by ccc of that stage.
Choose `b_i ∈ M` outside `A i`. By regularity in `B`, choose a positive
reduction `a_i ∈ A i` of `b_i`, using Lemma 7.8.

The nonzero limit indices form a club by `Paper.isClub_isSuccLimit`, and hence
are stationary because the cofinality differs from `ℵ₀`. At each such index,
continuity puts `a_i` in `A (f i)` for some `f i < i`. Extend `f` arbitrarily
off the club and apply Lemma 7.9. There are an index `β` and a stationary set
`S` of nonzero limits with `f i = β` for `i ∈ S`. All the reductions for `S`
are positive elements of the ccc stage `A β`, and `β < i` on `S`.

Apply `exists_countable_disjoint_compatible_cover` inside `A β` to this set of
reductions. It gives a countable pairwise disjoint set `D` of those reductions
such that every reduction has positive meet with a member of `D`. For each
`d ∈ D`, let `S_d` be the indices in `S` whose reduction meets `d` positively.
These sets cover `S`. The countable-union stationarity theorem gives some
`d ∈ D` for which `S_d` is stationary. Choose `ξ ∈ S` with `d = a_ξ`.

By the covering hypothesis choose a stage `j` containing `b_ξ`. A strict tail
above `max ξ j` is club, so choose `η ∈ S_d` above that bound. Both reductions
lie in `A β ⊆ A ξ` and have positive meet. Apply the reduction `a_ξ` to their
meet to get `e = a_ξ ⊓ a_η ⊓ b_ξ > 0`. Since `ξ < η` and `j < η`, all three
factors of `e` belong to `A η`; moreover `e ≤ a_η`. The reduction `a_η` gives
`e ⊓ b_η > 0`. But `b_ξ` and `b_η` are distinct members of `M`: the former
belongs to `A η`, whereas the latter was chosen outside it. Their meet is zero,
contradicting the positive meet just obtained. Thus every antichain is countable.
-/
theorem isCCC_of_regular_cardinal_chain {B : Type u} [BooleanAlgebra B]
    {I : Type v} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
    [Nonempty I] (hI : Cardinal.aleph0 < Order.cof I)
    (A : I → BooleanSubalgebra B) (hmono : Monotone A)
    (hccc : ∀ i, IsCCC (A i))
    (hregular : ∀ i, IsRegularEmbedding (A i).subtype)
    (hcontinuous : ∀ i : I, Order.IsSuccLimit i →
      ∀ b ∈ A i, ∃ j : I, j < i ∧ b ∈ A j)
    (hcover : ∀ b : B, ∃ i, b ∈ A i) : IsCCC B := by
  classical
  intro M hpos hdisj
  by_contra huncountable
  have houtside (i : I) : ∃ b ∈ M, b ∉ A i := by
    by_contra! hsub
    have hc : ((A i).subtype ⁻¹' M).Countable := by
      apply hccc i
      · intro a ha hz
        exact hpos a ha (congrArg Subtype.val hz)
      · intro a ha b hb hne
        apply disjoint_iff.mpr
        apply Subtype.ext
        exact disjoint_iff.mp (hdisj ha hb (fun h ↦ hne (Subtype.ext h)))
    apply huncountable
    apply (hc.image (A i).subtype).mono
    intro b hb
    exact ⟨⟨b, hsub b hb⟩, hb, rfl⟩
  choose b hb hboutside using houtside
  choose a ha hred using fun i ↦ exists_reduction_of_regular (A i) (hregular i)
    (b i) (bot_lt_iff_ne_bot.mpr (hpos _ (hb i)))
  have hearly (i : I) : ∃ j : I, Order.IsSuccLimit i → j < i ∧ (a i : B) ∈ A j := by
    by_cases hi : Order.IsSuccLimit i
    · obtain ⟨j, hj, haj⟩ := hcontinuous i hi (a i) (a i).property
      exact ⟨j, fun _ ↦ ⟨hj, haj⟩⟩
    · exact ⟨i, fun h ↦ (hi h).elim⟩
  choose f hf using hearly
  have hcof : Order.cof I ≠ Cardinal.aleph0 := hI.ne'
  obtain ⟨β, hS⟩ := exists_isStationary_preimage_singleton hcof
    ((Paper.isClub_isSuccLimit hI).isStationary hcof)
    (fun i hi ↦ (hf i hi).1)
  let S : Set I := {i | Order.IsSuccLimit i} ∩ f ⁻¹' {β}
  have hstage (i : I) (hi : i ∈ S) : β < i ∧ (a i : B) ∈ A β := by
    have heq : f i = β := hi.2
    simpa only [heq] using hf i hi.1
  let R : Set (A β) := {x | ∃ i ∈ S, (x : B) = (a i : B)}
  have hRpos : ∀ x ∈ R, x ≠ ⊥ := by
    rintro x ⟨i, hi, heq⟩ hx
    have hai : (a i : B) = ⊥ := heq.symm.trans (congrArg Subtype.val hx)
    exact ha i |>.ne' (Subtype.ext hai)
  obtain ⟨D, hDR, hDc, _, hDcover⟩ :=
    exists_countable_disjoint_compatible_cover (hccc β) R hRpos
  let T (d : D) : Set I := {i | i ∈ S ∧ (a i : B) ⊓ (d.val : B) ≠ ⊥}
  have hcoverS : S ⊆ ⋃ d : D, T d := by
    intro i hi
    let x : A β := ⟨a i, (hstage i hi).2⟩
    obtain ⟨d, hd, hxd⟩ := hDcover x ⟨i, hi, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨d, hd⟩, hi, ?_⟩
    intro hz
    exact hxd (Subtype.ext hz)
  have : Countable D := hDc.to_subtype
  obtain ⟨d, hdstat⟩ := (isStationary_iUnion_iff_of_countable hcof).mp
    (hS.mono hcoverS)
  obtain ⟨ξ, hξ, hdξ⟩ := hDR d.property
  obtain ⟨j, hbj⟩ := hcover (b ξ)
  have : NoMaxOrder I := (noTopOrder_iff_noMaxOrder I).mp
    (Order.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans hI))
  obtain ⟨k, hk⟩ := exists_gt (max ξ j)
  obtain ⟨η, hη, hkη⟩ := hdstat (t := Set.Ici k) (by
    refine ⟨?_, fun i ↦ ⟨max k i, le_max_left _ _, le_max_right _ _⟩⟩
    intro t ht htn _ i hi
    obtain ⟨l, hl⟩ := htn
    exact (ht hl).trans (hi.1 hl))
  have hξη : ξ < η := (lt_of_le_of_lt (le_max_left ξ j) hk).trans_le hkη
  have hjη : j < η := (lt_of_le_of_lt (le_max_right ξ j) hk).trans_le hkη
  have hηS : η ∈ S := hη.1
  have hmeet : (a ξ : B) ⊓ (a η : B) ≠ ⊥ := by
    simpa only [hdξ, inf_comm] using hη.2
  let c : A ξ := ⟨(a ξ : B) ⊓ (a η : B),
    (A ξ).inf_mem (a ξ).property (hmono (hstage ξ hξ).1.le (hstage η hηS).2)⟩
  have hcpos : ⊥ < c := bot_lt_iff_ne_bot.mpr
    (fun hz ↦ hmeet (congrArg Subtype.val hz))
  have hc : ⊥ < ((a ξ : B) ⊓ (a η : B)) ⊓ b ξ :=
    hred ξ c hcpos (show c ≤ a ξ from inf_le_left)
  let e : A η := ⟨((a ξ : B) ⊓ (a η : B)) ⊓ b ξ,
    (A η).inf_mem ((A η).inf_mem (hmono hξη.le (a ξ).property) (a η).property)
      (hmono hjη.le hbj)⟩
  have hepos : ⊥ < e := bot_lt_iff_ne_bot.mpr
    (fun hz ↦ hc.ne' (congrArg Subtype.val hz))
  have he : ⊥ < (e : B) ⊓ b η := hred η e hepos
    (show e ≤ a η from inf_le_left.trans inf_le_right)
  have hbne : b ξ ≠ b η := by
    intro heq
    exact hboutside η (heq ▸ hmono hjη.le hbj)
  have hzero : b ξ ⊓ b η = ⊥ := disjoint_iff.mp (hdisj (hb ξ) (hb η) hbne)
  apply he.ne'
  apply le_bot_iff.mp
  calc
    (e : B) ⊓ b η ≤ b ξ ⊓ b η := inf_le_inf_right _ inf_le_right
    _ = ⊥ := hzero

end Paper.BooleanAlgebra
