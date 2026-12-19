import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.OrderDensity

/-!
# Countable disjoint joins from a dense Boolean subalgebra

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 8.6, p. 60,
the maximal antichain and zero padding argument.

Every element of a complete ccc Boolean algebra is the ambient join of a countable
antichain from an order-dense Boolean subalgebra. Allowing zero padding gives an
indexed sequence, even when the antichain is finite or empty.
-/

namespace Paper.BooleanAlgebra

/-- Every element is a countable disjoint join from an order-dense Boolean subalgebra,
both as a set of positive elements and as a sequence with zero padding.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 8.6, p. 60.
All joins and disjointness relations are computed in the ambient complete algebra `C`;
no closure of `A` under countable joins is asserted. The first family contains only
strictly positive elements, while the sequence may contain zero.

Proof: Consider sets of positive members of `A` below `x` whose distinct members are
disjoint. The empty set is such a set. The union of any inclusion chain is another:
positivity and the bound hold memberwise, and any two elements belong together to
one set in the chain. Thus this union is an upper bound, including for the empty
chain. Zorn's lemma gives an inclusion-maximal such set `M`.

Put `y = sSup M`. Every member is below `x`, so `y ≤ x`. If `y ≠ x`, the Boolean
remainder `x ⊓ yᶜ` is positive: otherwise `x ≤ y`, contradicting the inequality.
Order density supplies a positive `a ∈ A` below this remainder. It is below `x` and
disjoint from every member of `M`, since those members are below `y`. It is not in
`M`, since that would put the positive `a` below both `y` and `yᶜ`. Adjoining `a`
therefore contradicts maximality. Hence `sSup M = x`. The ccc condition makes `M`
countable, because all its members are nonzero and pairwise disjoint.

Choose an injection from the subtype `M` into `ℕ`. At an index in its range, use
the uniquely indexed member of `M`, regarded as an element of `A`; at every other
index use the bottom element of `A`. Every term is below `x`. Distinct nonzero
terms come from distinct members of `M`, so all terms at distinct indices are
disjoint. Every member of `M` occurs, and the other terms are zero, so the ambient
indexed join is `sSup M = x`. For `x = ⊥`, take `M = ∅` and the all-zero sequence;
this also covers a subsingleton ambient algebra.
-/
theorem exists_countable_disjoint_dense_join {C : Type*} [CompleteBooleanAlgebra C]
    (hC : IsCCC C) (A : BooleanSubalgebra C) (hA : Paper.IsOrderDense (A : Set C))
    (x : C) :
    (∃ M : Set C, M ⊆ (A : Set C) ∧ M.Countable ∧
      (∀ a ∈ M, ⊥ < a ∧ a ≤ x) ∧ M.PairwiseDisjoint id ∧ sSup M = x) ∧
    ∃ a : ℕ → A, (∀ n, (a n : C) ≤ x) ∧
      Pairwise (fun m n ↦ Disjoint (a m : C) (a n : C)) ∧ (⨆ n, (a n : C)) = x := by
  classical
  let P : Set (Set C) := {M | M ⊆ (A : Set C) ∧
    (∀ a ∈ M, ⊥ < a ∧ a ≤ x) ∧ M.PairwiseDisjoint id}
  obtain ⟨M, hmax⟩ := zorn_subset P (by
    intro c hcp hc
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro a ⟨s, hs, ha⟩
      exact (hcp hs).1 ha
    · rintro a ⟨s, hs, ha⟩
      exact (hcp hs).2.1 a ha
    · rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩ hab
      rcases hc.total hs ht with hst | hts
      · exact (hcp ht).2.2 (hst ha) hb hab
      · exact (hcp hs).2.2 ha (hts hb) hab)
  rcases hmax.prop with ⟨hMA, hMb, hMd⟩
  have hjoin : sSup M = x := by
    have hle : sSup M ≤ x := sSup_le fun a ha ↦ (hMb a ha).2
    by_contra hne
    have hpos : ⊥ < x ⊓ (sSup M)ᶜ := by
      apply bot_lt_iff_ne_bot.mpr
      intro hbot
      exact hne (le_antisymm hle (disjoint_compl_right_iff.mp (disjoint_iff.mpr hbot)))
    obtain ⟨a, haA, hapos, hale⟩ := hA _ hpos
    have had : Disjoint a (sSup M) :=
      disjoint_compl_left.mono_left (hale.trans inf_le_right)
    have hnew : insert a M ∈ P := by
      refine ⟨Set.insert_subset haA hMA, ?_, hMd.insert ?_⟩
      · intro b hb
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact ⟨hapos, hale.trans inf_le_left⟩
        · exact hMb b hb
      · intro b hb _
        exact had.mono_right (le_sSup hb)
    have haM : a ∈ M := hmax.mem_of_prop_insert hnew
    exact (ne_of_gt hapos) (had.eq_bot_of_le (le_sSup haM))
  have hcount : M.Countable := hC M (fun a ha ↦ ne_of_gt (hMb a ha).1) hMd
  refine ⟨⟨M, hMA, hcount, hMb, hMd, hjoin⟩, ?_⟩
  let : Encodable M := hcount.toEncodable
  let a : ℕ → A := fun n ↦
    match Encodable.decode₂ M n with
    | some b => ⟨b, hMA b.property⟩
    | none => ⊥
  have ha_le : ∀ n, (a n : C) ≤ x := by
    intro n
    cases hn : Encodable.decode₂ M n with
    | none => simp [a, hn]
    | some b => simpa only [a, hn] using (hMb b b.property).2
  refine ⟨a, ha_le, ?_, ?_⟩
  · intro m n hmn
    cases hm : Encodable.decode₂ M m with
    | none => simp [a, hm]
    | some b =>
      cases hn : Encodable.decode₂ M n with
      | none => simp [a, hn]
      | some c =>
        have hbc : (b : C) ≠ (c : C) := by
          intro heq
          have heq' : b = c := Subtype.ext heq
          subst c
          exact hmn ((Encodable.decode₂_eq_some.mp hm).symm.trans
            (Encodable.decode₂_eq_some.mp hn))
        simpa only [a, hm, hn, Function.onFun, id_eq] using hMd b.property c.property hbc
  · apply le_antisymm (iSup_le ha_le)
    rw [← hjoin]
    refine sSup_le fun b hb ↦ ?_
    calc
      b = (a (Encodable.encode (⟨b, hb⟩ : M)) : C) := by
        simp [a, Encodable.decode₂_encode]
      _ ≤ ⨆ n, (a n : C) := le_iSup (fun n ↦ (a n : C)) _

end Paper.BooleanAlgebra
