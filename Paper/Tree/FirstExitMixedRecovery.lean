import Paper.Tree.FirstExitShape
import Paper.Tree.TripleFromRestrictions
import Paper.Tree.TerminalCommonPrefix
import Paper.Tree.SiblingRecordComparisons
import Paper.Tree.RestrictionValuePrefix
import Paper.Tree.RestrictionValueFinite
import Paper.Tree.RestrictFromPrefix
import Paper.Tree.InitialSegmentGeometry
import Paper.Tree.RestrictionValueNonroot
import Paper.Tree.RestrictionComposition

/-!
# Earlier restriction names and the three exit sibling records determine every

Source: Definitions 3.3–3.5 and Lemma 4.14, pp. 11–12 and 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- Earlier restriction names and the three exit sibling records determine every
mixed primitive test, for any restriction-closed set containing the root.
Source: Lemma 4.14, pp. 29–30, “What the tests can see” and “Counting the records”.

Proof: first-exit shape gives triples before k and exit restrictions of length
k+1. Equality of all earlier restriction names recovers each earlier triple, so
the two starting nodes have identical prefixes through k. The exit restrictions
therefore share a sibling fibre, and their records give the same equality and
both sibling comparisons with cut nodes. A later restriction cannot be in the
cut: restricting it at k would put every exit restriction in the cut, contrary
to first exit. This also handles equality of an unchanged outside value.
For a prefix test at i, a value of length at most i is nonroot and terminal, so
prefix equality reduces to equality. A longer value retains its starting prefix.
If i≤k these prefixes agree; if k<i, prefix equality with a cut node would make
their restrictions at k equal, contradicting restriction closure and first exit.
Initial segments reduce to equality or the root. A finite value at level n+1
is its starting node's n-th restriction with the normalization's choice. For
n<k it is a common earlier name; for n=k its sibling record applies; for n>k a
cut sibling would have the excluded prefix. An infinite value has no sibling
comparison. Equal starting lengths give equal normalized lengths in every case. -/
theorem firstExit_mixed_tests_of_records {L : Set (Ordinal.{u})} {I : Tree L}
    (K : Set I.Node) (hroot : I.root ∈ K)
    (hclosed : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K)
    (w w' : I.Node) (hw : w ∉ K) (hw' : w' ∉ K) (hlen : w.length = w'.length)
    (k : ℕ)
    (hk : (∃ m : Fin 3, w.restrict k m ∉ K) ∧
      ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ K)
    (hk' : (∃ m : Fin 3, w'.restrict k m ∉ K) ∧
      ∀ i < k, ∀ m : Fin 3, w'.restrict i m ∈ K)
    (hearlier : ∀ i < k, ∀ m : Fin 3, w.restrict i m = w'.restrict i m)
    (c : Fin 3 → Fin 3) (p : Fin 3 → Option K)
    (hrec : ∀ m, SiblingCutRecord K (w.restrict k m) (c m) (p m))
    (hrec' : ∀ m, SiblingCutRecord K (w'.restrict k m) (c m) (p m)) :
    ∀ s : RestrictionIndex, ∀ y ∈ K, ∀ test : PrimitiveTest,
      (test.Holds (w.restrictionValue s) y ↔
        test.Holds (w'.restrictionValue s) y) ∧
      (test.Holds y (w.restrictionValue s) ↔
        test.Holds y (w'.restrictionValue s)) := by
  classical
  have hs := firstExit_shape K hroot w hw k hk.2
  have hs' := firstExit_shape K hroot w' hw' k hk'.2
  have hentry : ∀ i < k, w.entry i = w'.entry i := by
    intro i hi
    apply RawNode.entry_eq_of_restrict_eq w.val w'.val i (hs.1 i hi) (hs'.1 i hi)
    intro m
    exact congrArg Subtype.val (hearlier i hi m)
  have hprefix : ∀ i ≤ k, w.rawPrefix i = w'.rawPrefix i := by
    intro i hi
    exact (RawNode.rawPrefix_eq_iff w.val w'.val i).mpr
      (fun j hj ↦ hentry j (hj.trans_le hi))
  have hcompar (m : Fin 3) (y : K) :
      (w.restrict k m = y.val ↔ w'.restrict k m = y.val) ∧
      (y.val.SiblingLess (w.restrict k m) ↔ y.val.SiblingLess (w'.restrict k m)) ∧
      ((w.restrict k m).SiblingLess y.val ↔ (w'.restrict k m).SiblingLess y.val) := by
    have hpk : (w.restrict k m).rawPrefix k = (w'.restrict k m).rawPrefix k := by
      rw [← Node.restrictionValue, Node.restrictionValue_rawPrefix w (some (k, m)) k
          (by rw [Node.restrictionValue, hs.2.2 m]; exact_mod_cast Nat.lt_succ_self k)]
      rw [← Node.restrictionValue, Node.restrictionValue_rawPrefix w' (some (k, m)) k
          (by rw [Node.restrictionValue, hs'.2.2 m]; exact_mod_cast Nat.lt_succ_self k)]
      exact hprefix k le_rfl
    obtain ⟨ts, a, a', ha, ha'⟩ :=
      Node.common_terminal_of_prefix k (hs.2.2 m) (hs'.2.2 m) hpk
    exact SiblingCutRecord.comparisons ha ha' (hrec m) (hrec' m) y
  have houtside (v : I.Node) (hv : ∃ m : Fin 3, v.restrict k m ∉ K)
      (j : ℕ) (hkj : k < j) (m : Fin 3) : v.restrict j m ∉ K := by
    intro hvj
    obtain ⟨n, hn⟩ := hv
    have hh := hclosed (v.restrict j m) hvj k n
    rw [(restriction_composition I).1, ite_eq_left hkj] at hh
    exact hn hh
  have hlength (s : RestrictionIndex) :
      (w.restrictionValue s).length = (w'.restrictionValue s).length := by
    cases s with
    | none => exact hlen
    | some p => simp only [Node.restrictionValue, Node.restrict_length, hlen]
  have hequal (s : RestrictionIndex) (y : K) :
      w.restrictionValue s = y.val ↔ w'.restrictionValue s = y.val := by
    cases s with
    | none =>
        change w = y.val ↔ w' = y.val
        exact iff_of_false (fun he ↦ hw (he ▸ y.property))
          (fun he ↦ hw' (he ▸ y.property))
    | some p =>
        rcases p with ⟨j, m⟩
        change w.restrict j m = y.val ↔ w'.restrict j m = y.val
        rcases lt_trichotomy j k with hj | rfl | hj
        · rw [hearlier j hj m]
        · exact (hcompar m y).1
        · exact iff_of_false
            (fun he ↦ houtside w hk.1 j hj m (he ▸ y.property))
            (fun he ↦ houtside w' hk'.1 j hj m (he ▸ y.property))
  have hnonroot : w ≠ I.root := fun he ↦ hw (he ▸ hroot)
  have hnonroot' : w' ≠ I.root := fun he ↦ hw' (he ▸ hroot)
  have hprefix_excluded (v : I.Node) (hv : ∃ m : Fin 3, v.restrict k m ∉ K)
      (s : RestrictionIndex) (i : ℕ) (hki : k < i)
      (hi : (i : Ordinal.{u}) < (v.restrictionValue s).length) (y : K) :
      (v.restrictionValue s).rawPrefix i ≠ y.val.rawPrefix i := by
    intro hp
    have hle : (v.restrictionValue s).length ≤ v.length := by
      cases s with
      | none => exact le_rfl
      | some p => rw [Node.restrictionValue, Node.restrict_length]; exact min_le_left _ _
    have hiw : (i : Ordinal.{u}) < v.length := hi.trans_le hle
    have hkt : ∃ t : Triple L, v.entry k = some (Sum.inl t) := by
      apply (RawNode.exists_entry_triple_iff v.val k).mpr
      exact (show ((k + 1 : ℕ) : Ordinal.{u}) ≤ (i : Ordinal.{u}) by
        exact_mod_cast Nat.succ_le_of_lt hki).trans_lt hiw
    have hpw : v.rawPrefix i = y.val.rawPrefix i :=
      (Node.restrictionValue_rawPrefix v s i hi).symm.trans hp
    obtain ⟨m, hm⟩ := hv
    have he : v.restrict k m = y.val.restrict k m :=
      Subtype.ext (RawNode.restrict_eq_of_rawPrefix_eq v.val y.val.val k i hki hkt hpw m)
    exact hm (he ▸ hclosed y.val y.property k m)
  have hprefix_tests (s : RestrictionIndex) (y : K) (i : ℕ) :
      Node.EqualPrefix i (w.restrictionValue s) y.val ↔
        Node.EqualPrefix i (w'.restrictionValue s) y.val := by
    by_cases hi : (w.restrictionValue s).length ≤ (i : Ordinal.{u})
    · have hi' : (w'.restrictionValue s).length ≤ (i : Ordinal.{u}) :=
        (hlength s).symm ▸ hi
      have reduce (v : I.Node) (hv : v ≠ I.root) (hvlen : v.length ≤ (i : Ordinal.{u})) :
          Node.EqualPrefix i v y.val ↔ v = y.val := by
        constructor
        · intro hp
          exact Subtype.ext (RawNode.eq_of_rawPrefix_eq_of_length_le
            (fun he ↦ hv (Subtype.ext he)) i hvlen hp)
        · rintro rfl; rfl
      exact (reduce _ (w.restrictionValue_ne_root hnonroot s) hi).trans
        ((hequal s y).trans (reduce _ (w'.restrictionValue_ne_root hnonroot' s) hi').symm)
    · have hi' : (i : Ordinal.{u}) < (w'.restrictionValue s).length :=
        hlength s ▸ lt_of_not_ge hi
      by_cases hik : i ≤ k
      · change (w.restrictionValue s).rawPrefix i = y.val.rawPrefix i ↔
          (w'.restrictionValue s).rawPrefix i = y.val.rawPrefix i
        rw [Node.restrictionValue_rawPrefix w s i (lt_of_not_ge hi),
          Node.restrictionValue_rawPrefix w' s i hi', hprefix i hik]
      · exact iff_of_false
          (hprefix_excluded w hk.1 s i (Nat.lt_of_not_ge hik) (lt_of_not_ge hi) y)
          (hprefix_excluded w' hk'.1 s i (Nat.lt_of_not_ge hik) hi' y)
  intro s y hy test
  let yc : K := ⟨y, hy⟩
  have heq := hequal s yc
  have heq' : y = w.restrictionValue s ↔ y = w'.restrictionValue s := by
    simpa only [eq_comm] using heq
  cases test with
  | equal => exact ⟨heq, heq'⟩
  | initialSegment =>
      change (_ ↔ _) ∧ (_ ↔ _)
      simp only [PrimitiveTest.Holds, Node.isInitialSegment_iff]
      exact ⟨or_congr (iff_of_false (w.restrictionValue_ne_root hnonroot s)
        (w'.restrictionValue_ne_root hnonroot' s)) heq, or_congr Iff.rfl heq'⟩
  | equalPrefix i =>
      have hp := hprefix_tests s yc i
      exact ⟨hp, by simpa only [PrimitiveTest.Holds, Node.EqualPrefix, eq_comm] using hp⟩
  | siblingLess =>
      change (_ ↔ _) ∧ (_ ↔ _)
      by_cases hfinite : ∃ n : ℕ, (w.restrictionValue s).length = (n + 1 : ℕ)
      · obtain ⟨n, hn⟩ := hfinite
        have hn' : (w'.restrictionValue s).length = (n + 1 : ℕ) :=
          (hlength s).symm.trans hn
        rcases lt_trichotomy n k with hnk | rfl | hkn
        · have hev : w.restrictionValue s = w'.restrictionValue s := by
            rw [Node.restrictionValue_of_finite_length w s n hn,
              Node.restrictionValue_of_finite_length w' s n hn', hearlier n hnk]
          rw [hev]
          exact ⟨Iff.rfl, Iff.rfl⟩
        · rw [Node.restrictionValue_of_finite_length w s n hn,
            Node.restrictionValue_of_finite_length w' s n hn']
          exact ⟨(hcompar _ yc).2.2, (hcompar _ yc).2.1⟩
        · have noSibling (v : I.Node) (hv : v.length = (n + 1 : ℕ))
              (hp : v.rawPrefix n ≠ y.rawPrefix n) :
              ¬ v.SiblingLess y ∧ ¬ y.SiblingLess v := by
            constructor
            · rintro ⟨j, hj, hj', hp', _⟩
              have he : j = n := by
                have : (j + 1 : ℕ) = n + 1 :=
                  Nat.cast_injective (R := Ordinal.{u}) (hj.symm.trans hv)
                omega
              subst j
              exact hp hp'
            · rintro ⟨j, hj, hj', hp', _⟩
              have he : j = n := by
                have : (j + 1 : ℕ) = n + 1 :=
                  Nat.cast_injective (R := Ordinal.{u}) (hj'.symm.trans hv)
                omega
              subst j
              exact hp hp'.symm
          have hi : (n : Ordinal.{u}) < (w.restrictionValue s).length := by
            rw [hn]; exact_mod_cast Nat.lt_succ_self n
          have hi' : (n : Ordinal.{u}) < (w'.restrictionValue s).length :=
            hlength s ▸ hi
          have hno := noSibling _ hn (hprefix_excluded w hk.1 s n hkn hi yc)
          have hno' := noSibling _ hn' (hprefix_excluded w' hk'.1 s n hkn hi' yc)
          exact ⟨iff_of_false hno.1 hno'.1, iff_of_false hno.2 hno'.2⟩
      · have noSibling (v : I.Node)
            (hv : ¬ ∃ n : ℕ, v.length = (n + 1 : ℕ)) :
            ¬ v.SiblingLess y ∧ ¬ y.SiblingLess v := by
          exact ⟨fun ⟨n, hn, _⟩ ↦ hv ⟨n, hn⟩,
            fun ⟨n, _, hn, _⟩ ↦ hv ⟨n, hn⟩⟩
        have hfinite' : ¬ ∃ n : ℕ, (w'.restrictionValue s).length = (n + 1 : ℕ) := by
          rintro ⟨n, hn⟩
          exact hfinite ⟨n, (hlength s).trans hn⟩
        have hno := noSibling _ hfinite
        have hno' := noSibling _ hfinite'
        exact ⟨iff_of_false hno.1 hno'.1, iff_of_false hno.2 hno'.2⟩

end Paper.Tree
