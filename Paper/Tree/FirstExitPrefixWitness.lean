import Paper.Tree.OmittedCutClosure
import Paper.Tree.TripleLength
import Paper.Tree.FirstExitShape
import Paper.Tree.RestrictAtTriple
import Paper.Tree.PrefixEntryExt

/-!
# A cut node naming the prefix at the first exit

Source: Lemma 4.14, p. 29, “The record at the first exit”.
-/

namespace Paper

universe u

/-- A support cut contains a terminal with the prefix before the first exit.
Source: Lemma 4.14, p. 29, “The record at the first exit”.

Proof: at level zero use the scalar-zero node in the retained block tagged zero
or one. Both tags and zero are below theta. At a positive level, display the
outside node as the shift of its unshifted summand node. Earlier restrictions
bound the tag and each scalar in its first k triples by beta. Append scalar zero
to those triples in the same summand; all finite nodes belong to the summand.
The support-shift identity proves cut membership. Shifting preserves length and
the first k entries, so the resulting node has the required length and prefix. -/
theorem omittedTree_first_exit_prefix_witness
    (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u})
    (hθ : (Cardinals.theta.{u}).ord ≤ β)
    (w : (omittedStationaryTree γ).Node) (hw : w ∉ omittedTreeCut γ β)
    (k : ℕ) (hearlier : ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ omittedTreeCut γ β) :
    ∃ q : omittedTreeCut γ β,
      q.val.length = (k + 1 : ℕ) ∧ q.val.rawPrefix k = w.rawPrefix k := by
  classical
  let lam := (Cardinals.lam.{u}).ord
  let H := omittedTags γ
  let K := stationarySummands H (omittedTags_subset γ)
  have hlam : 0 < lam := Cardinal.ord_pos.mpr (Cardinal.succ_pos _)
  have hθinf : Cardinal.aleph0 ≤ Cardinals.theta.{u} :=
    Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le
  have h1θ : (1 : Ordinal.{u}) < (Cardinals.theta.{u}).ord := by
    simpa using Cardinal.ord_lt_ord.mpr (Cardinal.one_lt_aleph0.trans_le hθinf)
  have h0β : (0 : Ordinal.{u}) < β := (zero_lt_one.trans h1θ).trans_le hθ
  let z : Scalar (Set.Iio lam) := ⟨0, hlam⟩
  have hshape := Tree.firstExit_shape (omittedTreeCut γ β)
    (omittedTreeCut_root_mem γ β) w hw k hearlier
  have build (xi : H) (ts : List (Triple (Set.Iio lam)))
      (htag : xi.val < β) (hlabels : ∀ t ∈ ts, ∀ m : Fin 3, (t m).val < β) :
      ∃ q : omittedTreeCut γ β,
        q.val.val = TaggedSum.shift lam H xi (.terminal ts z) := by
    let v : RawNode (Set.Iio lam) := .terminal ts z
    have hv : v ∈ K xi := terminal_mem_stationaryTree _ ts z
    let q : (omittedStationaryTree γ).Node :=
      ⟨TaggedSum.shift lam H xi v, Or.inr ⟨xi, v, hv, by simp [v], rfl⟩⟩
    have hq : q ∈ omittedTreeCut γ β := by
      change TaggedSum.support lam H K (TaggedSum.shift lam H xi v) ⊆ Set.Iio β
      rw [TaggedSum.support_shift lam hlam H (omittedTags_subset γ) K xi v hv
        (by simp [v])]
      rintro a (rfl | ha)
      · exact htag
      · rcases ha with ha | ⟨t, ht, m, rfl⟩
        · have ha0 : a = 0 := ha
          exact ha0 ▸ h0β
        · exact hlabels t ht m
    exact ⟨⟨q, hq⟩, rfl⟩
  by_cases hk : k = 0
  · subst k
    obtain ⟨tag, htag, hne⟩ :
        ∃ tag : Ordinal.{u}, tag < (Cardinals.theta.{u}).ord ∧ tag ≠ (γ : Ordinal.{u}) := by
      by_cases hγ : (γ : Ordinal.{u}) = 0
      · exact ⟨1, h1θ, by simp [hγ]⟩
      · exact ⟨0, zero_lt_one.trans h1θ, Ne.symm hγ⟩
    have hθlam : (Cardinals.theta.{u}).ord < lam :=
      Cardinal.ord_lt_ord.mpr (Order.lt_succ _)
    let xi : H := ⟨tag, htag.trans hθlam, hne⟩
    obtain ⟨q, hq⟩ := build xi [] (htag.trans_le hθ) (by simp)
    refine ⟨q, ?_, ?_⟩
    · change q.val.val.length = _
      rw [hq, (TaggedSum.construction_validity lam hlam H (omittedTags_subset γ) K).1
        xi (.terminal [] z) (terminal_mem_stationaryTree _ [] z)]
      rfl
    · change q.val.val.rawPrefix 0 = w.val.rawPrefix 0
      rw [hq]
      cases w.val <;> rfl
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    obtain hroot | ⟨xi, v, hv, hnv, heq⟩ := w.property
    · have he : w = (omittedStationaryTree γ).root := Subtype.ext hroot
      exact (hw (he ▸ omittedTreeCut_root_mem γ β)).elim
    have hlen : ((k + 1 : ℕ) : Ordinal.{u}) ≤ v.length := by
      rw [← (TaggedSum.construction_validity lam hlam H (omittedTags_subset γ) K).1
        xi v hv]
      exact heq.symm ▸ hshape.2.1
    have hsource : ∀ j < k, ∃ t : Triple (Set.Iio lam), v.entry j = some (Sum.inl t) := by
      intro j hj
      apply (RawNode.exists_entry_triple_iff v j).mpr
      exact (show ((j + 1 : ℕ) : Ordinal.{u}) < (k + 1 : ℕ) by
        exact_mod_cast Nat.add_lt_add_right hj 1).trans_le hlen
    have bounds (j : ℕ) (hj : j < k) (t : Triple (Set.Iio lam))
        (ht : v.entry j = some (Sum.inl t)) (m : Fin 3) :
        xi.val < β ∧ (t m).val < β := by
      have hh := hearlier j hj m
      change TaggedSum.support lam H K (w.val.restrict j m) ⊆ Set.Iio β at hh
      rw [← heq, TaggedSum.restrict_shift,
        TaggedSum.support_shift lam hlam H (omittedTags_subset γ) K xi
          (v.restrict j m) ((K xi).restrict_mem hv j m)
          (by rw [v.restrict_of_entry_triple j t ht m]; simp)] at hh
      refine ⟨hh (Set.mem_insert _ _), hh (Set.mem_insert_of_mem _ ?_)⟩
      rw [v.restrict_of_entry_triple j t ht m]
      exact Or.inl rfl
    have htag : xi.val < β := by
      obtain ⟨t, ht⟩ := hsource 0 hkpos
      exact (bounds 0 hkpos t ht 0).1
    have htriples : ∀ t ∈ v.triplePrefix k, ∀ m : Fin 3, (t m).val < β := by
      intro t ht m
      cases v with
      | root => simp [RawNode.triplePrefix] at ht
      | terminal ts a =>
          obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ht
          have hjk : j < k := (List.length_take .. ▸ hj).trans_le (Nat.min_le_left ..)
          have hjts : j < ts.length :=
            (List.length_take .. ▸ hj).trans_le (Nat.min_le_right ..)
          apply (bounds j hjk t ?_ m).2
          simp only [RawNode.entry, dite_eq_left hjts]
          congr 2
          simpa only [RawNode.triplePrefix, List.getElem_take, List.get_eq_getElem] using he
      | branch f =>
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
          exact (bounds j.val j.isLt (f j.val) rfl m).2
    obtain ⟨q, hq⟩ := build xi (v.triplePrefix k) htag htriples
    refine ⟨q, ?_, ?_⟩
    · change q.val.val.length = _
      rw [hq, (TaggedSum.construction_validity lam hlam H (omittedTags_subset γ) K).1
        xi _ (terminal_mem_stationaryTree _ _ z)]
      change (((v.triplePrefix k).length + 1 : ℕ) : Ordinal.{u}) = _
      congr 1
      cases v with
      | root => simp [RawNode.length] at hlen
      | terminal ts a =>
          have hkle : k ≤ ts.length := by
            change ((k + 1 : ℕ) : Ordinal.{u}) ≤ ((ts.length + 1 : ℕ) : Ordinal.{u}) at hlen
            have : k + 1 ≤ ts.length + 1 := by exact_mod_cast hlen
            omega
          simp [RawNode.triplePrefix, List.length_take, Nat.min_eq_left hkle]
      | branch f => simp [RawNode.triplePrefix]
    · change q.val.val.rawPrefix k = w.val.rawPrefix k
      rw [hq, ← heq]
      apply (RawNode.rawPrefix_eq_iff _ _ k).mpr
      intro j hj
      cases v with
      | root => simp [RawNode.length] at hlen
      | terminal ts a =>
          have hkle : k ≤ ts.length := by
            change ((k + 1 : ℕ) : Ordinal.{u}) ≤ ((ts.length + 1 : ℕ) : Ordinal.{u}) at hlen
            have : k + 1 ≤ ts.length + 1 := by exact_mod_cast hlen
            omega
          have hjts : j < ts.length := hj.trans_le hkle
          cases ts with
          | nil => simp at hkle; omega
          | cons t ts =>
              simp only [List.length_cons] at hkle hjts
              cases k with
              | zero => omega
              | succ n =>
                  cases j with
                  | zero => simp [RawNode.triplePrefix, TaggedSum.shift, RawNode.entry, lam, H]
                  | succ j =>
                      simp [RawNode.triplePrefix, TaggedSum.shift, RawNode.entry,
                        List.length_take, show j < n by omega, show j < ts.length by omega,
                        List.get_eq_getElem, lam, H]
      | branch f =>
          cases k with
          | zero => omega
          | succ n =>
              cases j with
              | zero => simp [RawNode.triplePrefix, List.ofFn_succ, TaggedSum.shift,
                  RawNode.entry, lam, H]
              | succ j =>
                  simp [RawNode.triplePrefix, List.ofFn_succ, TaggedSum.shift,
                    RawNode.entry, show j < n by omega, List.get_eq_getElem, lam, H]

end Paper
