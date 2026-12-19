import Paper.Tree.StationarySum
import Paper.Tree.FiniteScalarSupport
import Paper.Cardinal.Bounds

/-!
# A common cut bound for a small family of omitted-tree nodes

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 4.16,
printed page 31, using support from Definition 4.11 and regularity from Lemma 4.5.
-/

namespace Paper

universe u

/-- Any family of fewer than `lambda` nodes of `J_gamma` lies in one proper support
cut, whose endpoint may also be required to exceed a specified scalar.

Source: proof of Lemma 4.16, printed page 31 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Every unshifted node has countable scalar support: terminal support is
finite, and branch support is indexed by `Nat × Fin 3`. Regularity and uncountability
of `lambda` bound that support below `lambda`. A nonroot tagged node has this support
with its tag adjoined; the root has empty support. Thus each individual node lies
in a proper cut. Choose these cut bounds for the given family and take their
supremum. The family has size less than the cofinality of `lambda`, so this supremum
is below `lambda`. The successor of its maximum with the specified scalar remains
below the infinite initial ordinal `lambda.ord` and bounds every support strictly.
The argument also covers the empty family. -/
theorem omittedTree_small_family_cut_bound
    (γ : (Cardinals.lam.{u}).ord.ToType) {ι : Type u}
    (hι : Cardinal.mk ι < Cardinals.lam.{u})
    (w : ι → (omittedStationaryTree γ).Node)
    (a : Set.Iio (Cardinals.lam.{u}).ord) :
    ∃ r : (Cardinals.lam.{u}).ord.ToType,
      a.val < (r : Ordinal.{u}) ∧ ∀ i, w i ∈ omittedTreeCut γ (r : Ordinal.{u}) := by
  classical
  have hnode : ∀ w : (omittedStationaryTree γ).Node,
      ∃ r : (Cardinals.lam.{u}).ord.ToType,
        w ∈ omittedTreeCut γ (r : Ordinal.{u}) := by
    have hθ : Cardinal.aleph0 ≤ Cardinals.lam.{u} := by
      exact (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le).trans (Order.le_succ _)
    have hsource : ∀ v : RawNode (Set.Iio (Cardinals.lam.{u}).ord),
        ∃ b : Ordinal.{u}, b < (Cardinals.lam.{u}).ord ∧
          ∀ a ∈ v.scalarSupport, a < b := by
      intro v
      cases v with
      | root =>
          refine ⟨1, ?_, ?_⟩
          · simpa only [zero_add] using
              (Cardinal.isSuccLimit_ord hθ).add_one_lt
                (Cardinal.ord_pos.mpr (Cardinal.succ_pos _))
          · simp [RawNode.scalarSupport]
      | terminal ts s =>
          have hfin : (RawNode.scalarSupport (.terminal ts s)).Finite :=
            RawNode.terminal_scalarSupport_finite ts s
          by_cases hne : (RawNode.scalarSupport (.terminal ts s)).Nonempty
          · have hslt : sSup (RawNode.scalarSupport (.terminal ts s)) <
                (Cardinals.lam.{u}).ord := by
              apply (Set.Finite.csSup_lt_iff hfin hne).2
              intro a ha
              simp only [RawNode.scalarSupport, Set.mem_union, Set.mem_singleton_iff,
                Set.mem_ofPred_eq] at ha
              rcases ha with rfl | ⟨t, ht, m, rfl⟩
              · exact s.property
              · exact (t m).property
            let b := sSup (RawNode.scalarSupport (.terminal ts s))
            refine ⟨b + 1, (Cardinal.isSuccLimit_ord hθ).add_one_lt hslt, ?_⟩
            intro a ha
            exact (le_csSup hfin.bddAbove ha).trans_lt (lt_add_one b)
          · refine ⟨1, ?_, ?_⟩
            · simpa only [zero_add] using
                (Cardinal.isSuccLimit_ord hθ).add_one_lt
                  (Cardinal.ord_pos.mpr (Cardinal.succ_pos _))
            exact fun a ha ↦ (hne ⟨a, ha⟩).elim
      | branch g =>
          have hreg : (Cardinals.lam.{u}).IsRegular := Paper.cardinal_bounds.{u}.1
          have hprod : Cardinal.mk (ℕ × Fin 3) = Cardinal.aleph0 := by
            rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.mk_fintype]
            simp
          have hcoflt : Cardinal.aleph0 < (Cardinals.lam.{u}).ord.cof := by
            rw [hreg.cof_ord]
            exact (Cardinal.aleph0_lt_continuum.trans (Cardinal.cantor _)).trans (Order.lt_succ _)
          let b := ⨆ p : ℕ × Fin 3, (g p.1 p.2).val
          have hidx : Cardinal.lift.{u, 0} (Cardinal.mk (ℕ × Fin 3)) <
              (Ordinal.lift.{0, u} (Cardinals.lam.{u}).ord).cof := by
            rw [← Ordinal.lift_cof, hprod, Cardinal.lift_aleph0]
            simpa using hcoflt
          have hb : b < (Cardinals.lam.{u}).ord := by
            exact Ordinal.lift_iSup_lt_of_lt_cof hidx (fun p ↦ (g p.1 p.2).property)
          refine ⟨b + 1, (Cardinal.isSuccLimit_ord hθ).add_one_lt hb, ?_⟩
          intro a ha
          rcases ha with ⟨n, m, hm⟩
          simpa [hm] using
            (Ordinal.le_iSup (fun p : ℕ × Fin 3 ↦ (g p.1 p.2).val) (n, m)).trans_lt
              (lt_add_one b)
    intro w
    by_cases hw : w.val = RawNode.root
    · have hwroot : w = Tree.root (omittedStationaryTree γ) := Subtype.ext hw
      rw [hwroot]
      refine ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (Cardinal.succ_pos _)⟩, ?_⟩
      rw [mem_omittedTreeCut_iff]
      intro c hc
      simp [omittedTreeSupport, stationarySumSupport, TaggedSum.support,
        stationaryTaggedSum, omittedStationaryTree, TaggedSum.tree, Tree.root] at hc
    · have hmem : w.val ∈ TaggedSum.carrier (Cardinals.lam.{u}).ord
          (omittedTags γ) (stationarySummands (omittedTags γ) (omittedTags_subset γ)) := by
        have hwp := w.property
        change w.val ∈ TaggedSum.carrier (Cardinals.lam.{u}).ord
          (omittedTags γ) (stationarySummands (omittedTags γ) (omittedTags_subset γ)) at hwp
        exact hwp
      rcases hmem with hroot | ⟨xi, v, hv, hnv, heq⟩
      · exact (hw hroot).elim
      obtain ⟨b, hb, hsb⟩ := hsource v
      let a := max xi.val b
      have ha : a < (Cardinals.lam.{u}).ord := max_lt xi.property.1 hb
      have ha1 : a + 1 < (Cardinals.lam.{u}).ord :=
        (Cardinal.isSuccLimit_ord hθ).add_one_lt ha
      let r : (Cardinals.lam.{u}).ord.ToType := Ordinal.ToType.mk ⟨a + 1, ha1⟩
      refine ⟨r, (mem_omittedTreeCut_iff γ (r : Ordinal.{u}) w).2 ?_⟩
      have hsupp := TaggedSum.support_shift (Cardinals.lam.{u}).ord
        (Cardinal.ord_pos.mpr (Cardinal.succ_pos _)) (omittedTags γ)
        (omittedTags_subset γ)
        (stationarySummands (omittedTags γ) (omittedTags_subset γ)) xi v hv hnv
      intro c hc
      have hc' : c ∈ Set.insert xi.val v.scalarSupport := by
        have hc'' : c ∈ TaggedSum.support (Cardinals.lam.{u}).ord
            (omittedTags γ) (stationarySummands (omittedTags γ) (omittedTags_subset γ))
            (TaggedSum.shift (Cardinals.lam.{u}).ord (omittedTags γ) xi v) := by
          simpa [omittedTreeSupport, stationarySumSupport, heq] using hc
        rw [hsupp] at hc''
        exact hc''
      rcases hc' with rfl | hc'
      · simpa [r] using (le_max_left xi.val b).trans_lt (lt_add_one a)
      · simpa [r] using (hsb c hc').trans ((le_max_right xi.val b).trans_lt (lt_add_one a))
  choose b hb using hnode
  let B : ι → Ordinal.{u} := fun i ↦ (b (w i) : Ordinal.{u})
  have hreg : (Cardinals.lam.{u}).IsRegular := cardinal_bounds.{u}.1
  have hidx : Cardinal.mk ι < (Cardinals.lam.{u}).ord.cof := by
    rw [hreg.cof_ord]
    exact hι
  have hsup : (⨆ i, B i) < (Cardinals.lam.{u}).ord := by
    apply Ordinal.iSup_lt_of_lt_cof hidx
    intro i
    exact (b (w i)).toOrd.prop
  let d := max a.val (⨆ i, B i)
  have hd : d < (Cardinals.lam.{u}).ord := max_lt a.property hsup
  have hθ : Cardinal.aleph0 ≤ Cardinals.lam.{u} :=
    (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le).trans (Order.le_succ _)
  have hd1 : d + 1 < (Cardinals.lam.{u}).ord :=
    (Cardinal.isSuccLimit_ord hθ).add_one_lt hd
  let r : (Cardinals.lam.{u}).ord.ToType := Ordinal.ToType.mk ⟨d + 1, hd1⟩
  refine ⟨r, ?_, ?_⟩
  · simpa [r] using (le_max_left a.val (⨆ i, B i)).trans_lt (lt_add_one d)
  · intro i
    rw [mem_omittedTreeCut_iff]
    intro c hc
    have hcb := (mem_omittedTreeCut_iff γ (b (w i) : Ordinal.{u}) (w i)).mp
      (hb (w i)) c hc
    have hBd : (b (w i) : Ordinal.{u}) ≤ d :=
      (Ordinal.le_iSup B i).trans (le_max_right _ _)
    simpa [r] using hcb.trans (hBd.trans_lt (lt_add_one d))

end Paper
