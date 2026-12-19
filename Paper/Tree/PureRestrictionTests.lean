import Paper.Tree.RestrictionTestData
import Paper.Tree.RestrictionShape

/-!
# Pure primitive tests depend only on the starting length

Source: Definitions 3.5–3.6, pp. 12–13, and Lemma 4.14, pp. 29–30,
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper
universe u
/-- Entry observations recover truncated prefixes. -/
private theorem RawNode.rawPrefix_getElem? {L : Set (Ordinal.{u})} (v : RawNode L) (k i : ℕ) :
    (v.rawPrefix k)[i]? = if i < k then (v.entry i).map some else none := by
  cases v with
  | root => simp [RawNode.rawPrefix, RawNode.entry]
  | terminal ts a =>
    by_cases hik : i < k <;> by_cases hit : i < ts.length
    all_goals simp [RawNode.rawPrefix, RawNode.entry, List.getElem?_take,
      List.getElem?_append, List.getElem?_map, hik, hit]
    all_goals split <;> simp_all
    all_goals omega
  | branch f => simp [RawNode.rawPrefix, RawNode.entry, List.getElem?_ofFn]

/-- Prefix equality is pointwise entry equality before the truncation. -/
private theorem Tree.Node.equalPrefix_iff_entry {L : Set (Ordinal.{u})} {I : Tree L}
    (v w : I.Node) (k : ℕ) :
    Tree.Node.EqualPrefix k v w ↔ ∀ i < k, v.entry i = w.entry i := by
  constructor
  · intro h i hi
    have he := congrArg (fun l : List (RawEntry L) ↦ l[i]?) h
    simp only [Tree.Node.rawPrefix, RawNode.rawPrefix_getElem?, if_pos hi] at he
    exact Option.map_injective (Option.some_injective _) he
  · intro h
    apply List.ext_getElem?
    intro i
    simp only [Tree.Node.rawPrefix, RawNode.rawPrefix_getElem?]
    split
    · exact congrArg (Option.map some) (h i ‹i < k›)
    · rfl

/-- Length and entries determine a node. -/
private theorem Tree.Node.eq_iff_length_entry {L : Set (Ordinal.{u})} {I : Tree L}
    (v w : I.Node) : v = w ↔ v.length = w.length ∧ ∀ i, v.entry i = w.entry i := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨hl, he⟩
    apply Subtype.ext
    rcases v with ⟨v,hv⟩
    rcases w with ⟨w,hw⟩
    simp only [Tree.Node.length, Tree.Node.entry] at hl he
    cases v with
    | root =>
      cases w with
      | root => rfl
      | terminal ts a =>
        have hh := he ts.length
        simp [RawNode.entry] at hh
      | branch f =>
        have hh := he 0
        simp [RawNode.entry] at hh
    | terminal ts a =>
      cases w with
      | root => simp [RawNode.length] at hl
      | terminal ss b =>
        have hn : ts.length = ss.length := by simpa [RawNode.length] using hl
        have hs : ts = ss := by
          apply List.ext_getElem hn
          intro i hi hj
          simpa [RawNode.entry, hi, hj] using he i
        have ha : a = b := by simpa [RawNode.entry, hn] using he ts.length
        cases hs
        cases ha
        rfl
      | branch f =>
        have hh := he ts.length
        simp [RawNode.entry] at hh
    | branch f =>
      cases w with
      | root => simp [RawNode.length] at hl
      | terminal ts a =>
        have hh := he ts.length
        simp [RawNode.entry] at hh
      | branch g =>
        have hfg : f = g := by
          funext i
          simpa [RawNode.entry] using he i
        cases hfg
        rfl

namespace Tree
/-- Strict comparison of two scalar-tagged entries. -/
private def entryLess {L : Set (Ordinal.{u})} (x y : RawEntry L) : Prop :=
  ∃ a b : Scalar L, x = some (Sum.inr a) ∧ y = some (Sum.inr b) ∧ a < b

@[simp] private theorem entryLess_self {L : Set (Ordinal.{u})} (x : RawEntry L) :
    ¬ entryLess x x := by
  rintro ⟨a,b,ha,hb,hab⟩
  have : a = b := by simpa [ha] using hb
  subst b
  exact lt_irrefl _ hab

/-- Pointwise entry comparisons and lengths determine all primitive tests. -/
private theorem primitiveTests_of_entry_tests {L : Set (Ordinal.{u})} {I : Tree L}
    (v w v' w' : I.Node) (hv : v.length = v'.length) (hw : w.length = w'.length)
    (he : ∀ k, v.entry k = w.entry k ↔ v'.entry k = w'.entry k)
    (ho : ∀ k, entryLess (v.entry k) (w.entry k) ↔
      entryLess (v'.entry k) (w'.entry k)) (test : PrimitiveTest) :
    test.Holds v w ↔ test.Holds v' w' := by
  have hp : ∀ k, Node.EqualPrefix k v w ↔ Node.EqualPrefix k v' w' := by
    intro k
    rw [Node.equalPrefix_iff_entry, Node.equalPrefix_iff_entry]
    exact forall_congr' (fun i ↦ imp_congr_right (fun _ ↦ he i))
  cases test with
  | equal =>
    simp only [PrimitiveTest.Holds, Node.eq_iff_length_entry, hv, hw]
    exact and_congr Iff.rfl (forall_congr' he)
  | initialSegment =>
    simp only [PrimitiveTest.Holds, Node.IsInitialSegment, hv, hw]
    exact and_congr Iff.rfl (forall_congr' (fun i ↦ imp_congr_right (fun _ ↦ he i)))
  | equalPrefix k => exact hp k
  | siblingLess =>
    change (∃ n, v.length = _ ∧ w.length = _ ∧ Node.EqualPrefix n v w ∧
      entryLess (v.entry n) (w.entry n)) ↔
      (∃ n, v'.length = _ ∧ w'.length = _ ∧ Node.EqualPrefix n v' w' ∧
      entryLess (v'.entry n) (w'.entry n))
    exact exists_congr (fun n ↦ and_congr (by rw [hv])
      (and_congr (by rw [hw]) (and_congr (hp n) (ho n))))
end Tree
namespace Tree
private def entryTest {L : Set (Ordinal.{u})} (b : Bool) (x y : RawEntry L) : Prop :=
  if b then entryLess x y else x = y

private theorem terminal_self_restrict_entry {L : Set (Ordinal.{u})}
    (xs ys : List (Triple L)) (a b : Scalar L) (hlen : xs.length = ys.length)
    (i k : ℕ) (m : Fin 3) (order : Bool) :
    entryTest order ((RawNode.terminal xs a).entry k)
      (((RawNode.terminal xs a).restrict i m).entry k) ↔
    entryTest order ((RawNode.terminal ys b).entry k)
      (((RawNode.terminal ys b).restrict i m).entry k) := by
  by_cases hi : i < xs.length
  · have hi' : i < ys.length := by omega
    simp only [RawNode.restrict, dif_pos hi, dif_pos hi', RawNode.entry]
    by_cases hki : k < i
    · have hk : k < xs.length := by omega
      have hk' : k < ys.length := by omega
      cases order <;> simp [entryTest, entryLess, hki, hk, hk', List.length_take,
        Nat.min_eq_left hi.le, Nat.min_eq_left hi'.le]
    · by_cases hke : k = i
      · subst k
        cases order <;> simp [entryTest, entryLess, hi, hi', List.length_take,
          Nat.min_eq_left hi.le, Nat.min_eq_left hi'.le]
      · by_cases hk : k < xs.length
        · have hk' : k < ys.length := by omega
          cases order <;> simp [entryTest, entryLess, hki, hke, hk, hk', List.length_take,
            Nat.min_eq_left hi.le, Nat.min_eq_left hi'.le]
        · have hk' : ¬k < ys.length := by omega
          by_cases hkl : k = xs.length
          · subst k
            have hyki : ¬ys.length < i := by omega
            have hyke : ys.length ≠ i := by omega
            cases order <;> simp [entryTest, entryLess, hlen, hi, hi', hki, hke, hyki, hyke,
              List.length_take, Nat.min_eq_left hi.le, Nat.min_eq_left hi'.le]
          · cases order <;> simp [entryTest, entryLess, hki, hke, hk, hk', hkl, hlen,
              List.length_take, Nat.min_eq_left hi.le, Nat.min_eq_left hi'.le]
  · have hi' : ¬i < ys.length := by omega
    cases order <;> simp [entryTest, RawNode.restrict, hi, hi']

private theorem terminal_restrict_self_entry {L : Set (Ordinal.{u})}
    (xs ys : List (Triple L)) (a b : Scalar L) (hlen : xs.length = ys.length)
    (i k : ℕ) (m : Fin 3) (order : Bool) :
    entryTest order (((RawNode.terminal xs a).restrict i m).entry k)
      ((RawNode.terminal xs a).entry k) ↔
    entryTest order (((RawNode.terminal ys b).restrict i m).entry k)
      ((RawNode.terminal ys b).entry k) := by
  cases order with
  | false => simpa [entryTest, eq_comm] using
      terminal_self_restrict_entry xs ys a b hlen i k m false
  | true =>
    by_cases hi : i < xs.length
    · have hi' : i < ys.length := by omega
      simp only [RawNode.restrict, dif_pos hi, dif_pos hi', RawNode.entry]
      by_cases hki : k < i <;> by_cases hke : k = i
      all_goals simp_all [entryTest, entryLess, List.length_take,
        Nat.min_eq_left hi.le, Nat.min_eq_left hi'.le]
    · have hi' : ¬i < ys.length := by omega
      simp [entryTest, RawNode.restrict, hi, hi']

private theorem terminal_restrictions_entry {L : Set (Ordinal.{u})}
    (xs ys : List (Triple L)) (a b : Scalar L) (hlen : xs.length = ys.length)
    (i j k : ℕ) (m n : Fin 3) (order : Bool)
    (hi : i < xs.length) (hj : j < xs.length)
    (hi' : i < ys.length) (hj' : j < ys.length) :
    entryTest order ((RawNode.terminal (xs.take i) (xs[i] m)).entry k)
      ((RawNode.terminal (xs.take j) (xs[j] n)).entry k) ↔
    entryTest order ((RawNode.terminal (ys.take i) (ys[i] m)).entry k)
      ((RawNode.terminal (ys.take j) (ys[j] n)).entry k) := by
  simp only [RawNode.entry, List.length_take, Nat.min_eq_left hi.le,
    Nat.min_eq_left hi'.le, Nat.min_eq_left hj.le, Nat.min_eq_left hj'.le]
  by_cases hki : k < i <;> by_cases hkj : k < j
  · cases order <;> simp [entryTest, entryLess, hki, hkj]
  · by_cases hkej : k = j
    · subst k; cases order <;> simp_all [entryTest, entryLess]
    · by_cases hji : j < i <;> cases order <;>
        simp [entryTest, entryLess, hki, hkj, hkej, hji]
  · by_cases hkei : k = i
    · subst k; cases order <;> simp_all [entryTest, entryLess]
    · by_cases hij : i < j <;> cases order <;>
        simp [entryTest, entryLess, hki, hkj, hkei, hij]
  · by_cases hkei : k = i <;> by_cases hkej : k = j
    · subst k; cases order <;> simp_all [entryTest, entryLess]
    · subst k; cases order <;> simp_all [entryTest, entryLess]
    · subst k; cases order <;> simp_all [entryTest, entryLess]
    · by_cases hij : i < j <;> by_cases hji : j < i <;> cases order <;>
        simp [entryTest, entryLess, hki, hkj, hkei, hkej, hij, hji]

private theorem terminal_values_entry {L : Set (Ordinal.{u})} {I : Tree L}
    (xs ys : List (Triple L)) (a b : Scalar L)
    (hx : RawNode.terminal xs a ∈ I) (hy : RawNode.terminal ys b ∈ I)
    (hlen : xs.length = ys.length) (s t : RestrictionIndex) (k : ℕ) (order : Bool) :
    entryTest order ((Node.restrictionValue ⟨RawNode.terminal xs a, hx⟩ s).entry k)
      ((Node.restrictionValue ⟨RawNode.terminal xs a, hx⟩ t).entry k) ↔
    entryTest order ((Node.restrictionValue ⟨RawNode.terminal ys b, hy⟩ s).entry k)
      ((Node.restrictionValue ⟨RawNode.terminal ys b, hy⟩ t).entry k) := by
  cases s with
  | none =>
    cases t with
    | none => cases order <;> simp [entryTest]
    | some p => exact terminal_self_restrict_entry xs ys a b hlen p.1 k p.2 order
  | some p =>
    rcases p with ⟨i,m⟩
    cases t with
    | none => exact terminal_restrict_self_entry xs ys a b hlen i k m order
    | some q =>
      rcases q with ⟨j,n⟩
      by_cases hi : i < xs.length <;> by_cases hj : j < xs.length
      · have hi' : i < ys.length := by omega
        have hj' : j < ys.length := by omega
        simpa only [Node.restrictionValue, Node.restrict, RawNode.restrict,
          dif_pos hi, dif_pos hi', dif_pos hj, dif_pos hj', Node.entry, List.get_eq_getElem] using
          terminal_restrictions_entry xs ys a b hlen i j k m n order hi hj hi' hj'
      · have hi' : i < ys.length := by omega
        have hj' : ¬j < ys.length := by omega
        simpa only [Node.restrictionValue, Node.restrict, RawNode.restrict,
          dif_pos hi, dif_pos hi', dif_neg hj, dif_neg hj', Node.entry] using
          terminal_restrict_self_entry xs ys a b hlen i k m order
      · have hi' : ¬i < ys.length := by omega
        have hj' : j < ys.length := by omega
        simpa only [Node.restrictionValue, Node.restrict, RawNode.restrict,
          dif_neg hi, dif_neg hi', dif_pos hj, dif_pos hj', Node.entry, List.get_eq_getElem] using
          terminal_self_restrict_entry xs ys a b hlen j k n order
      · have hi' : ¬i < ys.length := by omega
        have hj' : ¬j < ys.length := by omega
        cases order <;> simp [Node.restrictionValue, Node.restrict, RawNode.restrict,
          hi, hi', hj, hj', entryTest]

private theorem branch_values_entry {L : Set (Ordinal.{u})} {I : Tree L}
    (f g : ℕ → Triple L) (hx : RawNode.branch f ∈ I) (hy : RawNode.branch g ∈ I)
    (s t : RestrictionIndex) (k : ℕ) (order : Bool) :
    entryTest order ((Node.restrictionValue ⟨RawNode.branch f, hx⟩ s).entry k)
      ((Node.restrictionValue ⟨RawNode.branch f, hx⟩ t).entry k) ↔
    entryTest order ((Node.restrictionValue ⟨RawNode.branch g, hy⟩ s).entry k)
      ((Node.restrictionValue ⟨RawNode.branch g, hy⟩ t).entry k) := by
  cases s with
  | none =>
    cases t with
    | none => cases order <;> simp [entryTest]
    | some p =>
      rcases p with ⟨i,m⟩
      by_cases hki : k < i <;> by_cases hke : k = i <;> cases order <;>
        simp_all [entryTest, entryLess, Node.restrictionValue, Node.restrict,
          RawNode.restrict, Node.entry, RawNode.entry]
  | some p =>
    rcases p with ⟨i,m⟩
    cases t with
    | none =>
      by_cases hki : k < i <;> by_cases hke : k = i <;> cases order <;>
        simp_all [entryTest, entryLess, Node.restrictionValue, Node.restrict,
          RawNode.restrict, Node.entry, RawNode.entry]
    | some q =>
      rcases q with ⟨j,n⟩
      by_cases hki : k < i <;> by_cases hkj : k < j <;>
        by_cases hkei : k = i <;> by_cases hkej : k = j <;> cases order
      all_goals simp_all [entryTest, entryLess, Node.restrictionValue, Node.restrict,
        RawNode.restrict, Node.entry, RawNode.entry]
      all_goals simp_all only [Nat.not_lt.mpr hki, Nat.not_lt.mpr hkj, ite_false]

private theorem values_entry {L : Set (Ordinal.{u})} {I : Tree L}
    (w w' : I.Node) (hlen : w.length = w'.length)
    (s t : RestrictionIndex) (k : ℕ) (order : Bool) :
    entryTest order ((w.restrictionValue s).entry k) ((w.restrictionValue t).entry k) ↔
    entryTest order ((w'.restrictionValue s).entry k) ((w'.restrictionValue t).entry k) := by
  rcases w with ⟨w,hw⟩
  rcases w' with ⟨w',hw'⟩
  cases w with
  | root =>
    cases w' with
    | root => rfl
    | terminal ys b =>
      have hh : False := by
        have h0 : (0 : Ordinal.{u}) < (ys.length + 1 : ℕ) := by
          exact_mod_cast Nat.zero_lt_succ ys.length
        exact (ne_of_lt h0) hlen
      exact hh.elim
    | branch g =>
      have h0 : (0 : Ordinal.{u}) < Ordinal.omega0 := by
        simpa using (Ordinal.natCast_lt_omega0 (u := u) 1)
      simp only [Node.length, RawNode.length] at hlen
      exact (ne_of_lt h0 hlen).elim
  | terminal xs a =>
    cases w' with
    | root =>
      have h0 : (0 : Ordinal.{u}) < (xs.length + 1 : ℕ) := by
        exact_mod_cast Nat.zero_lt_succ xs.length
      simp only [Node.length, RawNode.length] at hlen
      exact (ne_of_gt h0 hlen).elim
    | terminal ys b =>
      have hlen' : xs.length = ys.length := by simpa [Node.length, RawNode.length] using hlen
      exact terminal_values_entry xs ys a b hw hw' hlen' s t k order
    | branch g =>
      have hh := Ordinal.natCast_lt_omega0 (xs.length + 1)
      simp only [Node.length, RawNode.length] at hlen
      exact False.elim (ne_of_lt hh hlen)
  | branch f =>
    cases w' with
    | root =>
      have h0 : (0 : Ordinal.{u}) < Ordinal.omega0 := by
        simpa using (Ordinal.natCast_lt_omega0 (u := u) 1)
      simp only [Node.length, RawNode.length] at hlen
      exact (ne_of_gt h0 hlen).elim
    | terminal ys b =>
      have hh := Ordinal.natCast_lt_omega0 (ys.length + 1)
      simp only [Node.length, RawNode.length] at hlen
      exact False.elim (ne_of_lt hh hlen.symm)
    | branch g => exact branch_values_entry f g hw hw' s t k order

/-- Equal starting lengths give the same primitive tests between corresponding
normalized restriction values.
Source: Lemma 4.14, p. 30, “Counting the records”. -/
theorem primitiveTests_restrictions_of_length_eq
    {L : Set (Ordinal.{u})} {I : Tree L} (w w' : I.Node)
    (hlen : w.length = w'.length) (s t : RestrictionIndex) (test : PrimitiveTest) :
    test.Holds (w.restrictionValue s) (w.restrictionValue t) ↔
      test.Holds (w'.restrictionValue s) (w'.restrictionValue t) := by
  have hlength : ∀ r, (w.restrictionValue r).length = (w'.restrictionValue r).length := by
    intro r
    cases r with
    | none => exact hlen
    | some p => simp only [Node.restrictionValue, Node.restrict_length, hlen]
  exact primitiveTests_of_entry_tests _ _ _ _ (hlength s) (hlength t)
    (fun k ↦ values_entry w w' hlen s t k false)
    (fun k ↦ values_entry w w' hlen s t k true) test
end Tree
end Paper
