import Mathlib.Tactic.FinCases
import Paper.Tree.FirstExitShape
import Paper.Tree.TerminalCommonPrefix
import Paper.Tree.RestrictionValuePrefix
import Paper.Tree.RestrictionValueFinite
import Paper.Tree.RestrictFromPrefix
import Paper.Tree.RestrictionValueNonroot
import Paper.Tree.CompletePrefixRecovery
import Paper.Tree.SiblingOrderTrans
import Paper.Tree.FirstExitCutValues
import Paper.Tree.SiblingCutRecordExists
import Paper.Tree.QuantifierFreeType

/-!
# Quantifier-free definitions from a first-exit prefix witness

Source: Lemma 4.14, pp. 29–30, “What the tests can see”.
-/

namespace Paper.Tree

universe u

open FirstOrder.Language FirstOrder.Language.Structure

/-- A cut prefix witness and three sibling records give finite definitions of
all normalized prefix and sibling comparisons over a restriction-closed set.
Source: Lemma 4.14, pp. 29–30.

Proof: list the three blocks of k earlier restrictions, the prefix witness, and
the three optional sibling-record parameters (padding absence by the root).
The list has length 3k+4. An inside exit is named by its case-zero parameter.
Restriction composition shows every inside normalized value is thus named.
For a prefix cutoff beyond the fixed value's length use named equality, or
false for an outside value. Otherwise the normalized value retains the starting
prefix: use an earlier restriction below k, the witness at k, and false above
k. The last case follows because a matching cut prefix would have the exiting
restriction by the restriction-from-prefix identity.
An infinite value has no siblings. A finite value of length n+1 equals its
starting node's n-th restriction. Below k it is named; above k its prefix is
excluded. At k use the sibling record. In case zero the node is named. In case
one its right comparison is equality to the least upper sibling or being above
that sibling. In case two its right comparison is false. For either outside
case the reverse comparison is membership in the sibling fibre and failure of
the right comparison, by trichotomy of the final scalar. Fibre membership is a
level atom conjoined with prefix equality to the witness. All constructions use
only atomic formulas and Boolean operations. -/
theorem firstExit_prefix_sibling_definitions {L : Set (Ordinal.{u})} {I : Tree L}
    (K : Set I.Node) (hroot : I.root ∈ K)
    (hclosed : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K)
    (w : I.Node) (hw : w ∉ K) (k : ℕ)
    (hk : (∃ m : Fin 3, w.restrict k m ∉ K) ∧
      ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ K)
    (q : K) (hq : q.val.length = (k + 1 : ℕ))
    (hqp : q.val.rawPrefix k = w.rawPrefix k) :
    ∃ P : List K, P.length ≤ 3 * k + 4 ∧
      (∀ i ≤ k, ∀ m : Fin 3, w.restrict i m ∈ K →
        w.restrict i m ∈ P.map Subtype.val) ∧
      ∀ s : I.Node, (s = w ∨ ∃ i m, s = w.restrict i m) →
        (∀ i, ∃ F : QFFormula Unit (Fin (P.map Subtype.val).length),
          ∀ y : K, s.EqualPrefix i y.val ↔
            F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
        (∃ F G : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
          (s.SiblingLess y.val ↔
            F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
          (y.val.SiblingLess s ↔
            G.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get))) := by
  classical
  have hshape := firstExit_shape K hroot w hw k hk.2
  have hex (m : Fin 3) := exists_siblingCutRecord K (w.restrict k m) k (hshape.2.2 m)
  choose c p hrec using hex
  let d (m : Fin 3) : K := (p m).getD ⟨I.root, hroot⟩
  let earlier (m : Fin 3) : List K :=
    List.ofFn (fun i : Fin k ↦ ⟨w.restrict i.val m, hk.2 i.val i.isLt m⟩)
  let P := earlier 0 ++ (earlier 1 ++ (earlier 2 ++ [q, d 0, d 1, d 2]))
  have hblock (m : Fin 3) : ∀ x ∈ earlier m, x ∈ P := by
    intro x hx
    fin_cases m <;> simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil] <;>
      tauto
  have hd (m : Fin 3) : d m ∈ P := by
    fin_cases m <;> simp [P]
  have hnames : ∀ i ≤ k, ∀ m : Fin 3, w.restrict i m ∈ K →
      w.restrict i m ∈ P.map Subtype.val := by
    intro i hik m hiK
    by_cases hi : i < k
    · apply List.mem_map.mpr
      refine ⟨⟨w.restrict i m, hiK⟩, hblock m _ ?_, rfl⟩
      exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
    · have he : i = k := by omega
      subst i
      have hp : p m = some ⟨w.restrict k m, hiK⟩ := by
        rcases hrec m with ⟨_, _, hp⟩ | ⟨_, hn, _⟩ | ⟨_, _, hn, _⟩
        · exact hp
        · exact (hn hiK).elim
        · exact (hn hiK).elim
      have he : d m = ⟨w.restrict k m, hiK⟩ := by simp [d, hp]
      exact List.mem_map.mpr ⟨d m, hd m, congrArg Subtype.val he⟩
  refine ⟨P, ?_, hnames, ?_⟩
  · simp only [P, earlier, List.length_append, List.length_ofFn,
      List.length_cons, List.length_nil]
    omega
  let params := (P.map Subtype.val).get
  let A : language.Term ((Unit ⊕ Fin (P.map Subtype.val).length) ⊕ Fin 0) :=
    .var (.inl (.inl ()))
  let B (j : Fin (P.map Subtype.val).length) :
      language.Term ((Unit ⊕ Fin (P.map Subtype.val).length) ⊕ Fin 0) :=
    .var (.inl (.inr j))
  let bot : QFFormula Unit (Fin (P.map Subtype.val).length) := ⟨⊥, .falsum⟩
  have namedEq (z : I.Node) (hz : z ∈ P.map Subtype.val) :
      ∃ F : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
        z = y.val ↔ F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params) := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hz
    refine ⟨⟨(B j).bdEqual A, (BoundedFormula.IsAtomic.equal (B j) A).isQF⟩, ?_⟩
    intro y
    change z = y.val ↔ params j = y.val
    rw [show params j = z from hj]
  have namedRel (r : language.Relations 2) (z : I.Node) (hz : z ∈ P.map Subtype.val) :
      ∃ F G : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
        (RelMap (L := language) r ![z, y.val] ↔
          F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params)) ∧
        (RelMap (L := language) r ![y.val, z] ↔
          G.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params)) := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hz
    refine ⟨⟨Relations.boundedFormula₂ (L := language) r (B j) A,
      (BoundedFormula.IsAtomic.rel _ _).isQF⟩,
      ⟨Relations.boundedFormula₂ (L := language) r A (B j),
        (BoundedFormula.IsAtomic.rel _ _).isQF⟩, ?_⟩
    intro y
    simp only [Formula.Realize]
    rw [BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₂]
    change (RelMap (L := language) r ![z, y.val] ↔
      RelMap (L := language) r ![params j, y.val]) ∧
      (RelMap (L := language) r ![y.val, z] ↔
      RelMap (L := language) r ![y.val, params j])
    rw [show params j = z from hj]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hEq (s : RestrictionIndex) :
      ∃ F : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
        w.restrictionValue s = y.val ↔
          F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params) := by
    by_cases hs : w.restrictionValue s ∈ K
    · have hn : w.restrictionValue s = w ∨ ∃ i m, w.restrictionValue s = w.restrict i m := by
        cases s with
        | none => exact Or.inl rfl
        | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
      obtain ⟨i, hi, m, he⟩ := inside_normalized_value_before_exit K hclosed w hw k hk.1
        (w.restrictionValue s) hn hs
      exact namedEq _ (he ▸ hnames i hi m (he ▸ hs))
    · refine ⟨bot, fun y ↦ ?_⟩
      exact iff_of_false (fun he ↦ hs (he ▸ y.property)) id
  have excluded (s : RestrictionIndex) (i : ℕ) (hki : k < i)
      (hi : (i : Ordinal.{u}) < (w.restrictionValue s).length) (y : K) :
      (w.restrictionValue s).rawPrefix i ≠ y.val.rawPrefix i := by
    intro hp
    have hle : (w.restrictionValue s).length ≤ w.length := by
      cases s with
      | none => exact le_rfl
      | some p => rw [Node.restrictionValue, Node.restrict_length]; exact min_le_left _ _
    have hiw := hi.trans_le hle
    have hkt : ∃ t : Triple L, w.entry k = some (Sum.inl t) := by
      apply (RawNode.exists_entry_triple_iff w.val k).mpr
      exact (show ((k + 1 : ℕ) : Ordinal.{u}) ≤ (i : Ordinal.{u}) by
        exact_mod_cast Nat.succ_le_of_lt hki).trans_lt hiw
    have hpw := (Node.restrictionValue_rawPrefix w s i hi).symm.trans hp
    obtain ⟨m, hm⟩ := hk.1
    have he : w.restrict k m = y.val.restrict k m :=
      Subtype.ext (RawNode.restrict_eq_of_rawPrefix_eq w.val y.val.val k i hki hkt hpw m)
    exact hm (he ▸ hclosed y.val y.property k m)
  have hnonroot : w ≠ I.root := fun he ↦ hw (he ▸ hroot)
  have prefixDef (s : RestrictionIndex) (i : ℕ) :
      ∃ F : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
        (w.restrictionValue s).EqualPrefix i y.val ↔
          F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params) := by
    by_cases hi : (w.restrictionValue s).length ≤ (i : Ordinal.{u})
    · obtain ⟨F, hF⟩ := hEq s
      refine ⟨F, fun y ↦ ?_⟩
      apply Iff.trans ?_ (hF y)
      constructor
      · intro hp
        apply Subtype.ext
        exact RawNode.eq_of_rawPrefix_eq_of_length_le
          (fun he ↦ w.restrictionValue_ne_root hnonroot s (Subtype.ext he)) i hi hp
      · intro he
        rw [he]
        rfl

    · have hil := lt_of_not_ge hi
      by_cases hik : i ≤ k
      · obtain ⟨z, hz, hp⟩ : ∃ z : I.Node,
            z ∈ P.map Subtype.val ∧ z.rawPrefix i = w.rawPrefix i := by
          by_cases he : i = k
          · subst i
            exact ⟨q.val, List.mem_map.mpr ⟨q, by simp [P], rfl⟩, hqp⟩
          · have hik' : i < k := by omega
            have hrl : (w.restrict i 0).length = (i + 1 : ℕ) := by
              rw [Node.restrict_length, min_eq_right]
              exact (show ((i + 1 : ℕ) : Ordinal.{u}) ≤ (k + 1 : ℕ) by
                exact_mod_cast Nat.add_le_add_right hik 1).trans hshape.2.1
            refine ⟨w.restrict i 0, hnames i hik 0 (hk.2 i hik' 0), ?_⟩
            apply Node.restrictionValue_rawPrefix w (some (i, 0)) i
            change (i : Ordinal.{u}) < (w.restrict i 0).length
            rw [hrl]
            exact_mod_cast Nat.lt_succ_self i
        obtain ⟨F, _, hF⟩ := namedRel (.equalPrefix i) z hz
        refine ⟨F, fun y ↦ ?_⟩
        change (w.restrictionValue s).rawPrefix i = y.val.rawPrefix i ↔ _
        rw [Node.restrictionValue_rawPrefix w s i hil, ← hp]
        exact (hF y).1
      · exact ⟨bot, fun y ↦ iff_of_false (excluded s i (Nat.lt_of_not_ge hik) hil y) id⟩
  have fibreOfSibling {r y : I.Node} (hr : r.length = (k + 1 : ℕ))
      (hy : r.SiblingLess y ∨ y.SiblingLess r) :
      y.length = (k + 1 : ℕ) ∧ r.rawPrefix k = y.rawPrefix k := by
    rcases hy with ⟨n, hn, hn', hp, _⟩ | ⟨n, hn', hn, hp, _⟩
    all_goals
      have he : n = k := by
        have : n + 1 = k + 1 := Nat.cast_injective (R := Ordinal.{u}) (hn.symm.trans hr)
        omega
      subst n
    · exact ⟨hn', hp⟩
    · exact ⟨hn', hp.symm⟩
  have reverse {r : I.Node} (hr : r.length = (k + 1 : ℕ)) (hn : r ∉ K) (y : K) :
      y.val.SiblingLess r ↔
        (y.val.length = (k + 1 : ℕ) ∧ r.rawPrefix k = y.val.rawPrefix k) ∧
          ¬ r.SiblingLess y.val := by
    constructor
    · intro hy
      have hf := fibreOfSibling hr (Or.inr hy)
      obtain ⟨ts, a, b, ha, hb⟩ := Node.common_terminal_of_prefix k hr hf.1 hf.2
      refine ⟨hf, fun hh ↦ ?_⟩
      exact lt_asymm ((Node.siblingLess_terminal_iff hb ha).mp hy).2
        ((Node.siblingLess_terminal_iff ha hb).mp hh).2
    · rintro ⟨hf, hh⟩
      obtain ⟨ts, a, b, ha, hb⟩ := Node.common_terminal_of_prefix k hr hf.1 hf.2
      have hne : a ≠ b := by
        intro he
        have heq : r = y.val :=
          Subtype.ext (ha.trans ((congrArg (RawNode.terminal ts) he).trans hb.symm))
        exact hn (heq ▸ y.property)
      apply (Node.siblingLess_terminal_iff hb ha).mpr
      refine ⟨rfl, lt_of_le_of_ne (le_of_not_gt ?_) (Ne.symm hne)⟩
      intro hab
      exact hh ((Node.siblingLess_terminal_iff ha hb).mpr ⟨rfl, hab⟩)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp
    (show q.val ∈ P.map Subtype.val from List.mem_map.mpr ⟨q, by simp [P], rfl⟩)
  let Lev : QFFormula Unit (Fin (P.map Subtype.val).length) :=
    ⟨Relations.boundedFormula (L := language) (.finiteLevel (k + 1)) ![A],
      (BoundedFormula.IsAtomic.rel _ _).isQF⟩
  let Pre : QFFormula Unit (Fin (P.map Subtype.val).length) :=
    ⟨Relations.boundedFormula (L := language) (.equalPrefix k) ![B j, A],
      (BoundedFormula.IsAtomic.rel _ _).isQF⟩
  let Guard : QFFormula Unit (Fin (P.map Subtype.val).length) :=
    ⟨Lev.val ⊓ Pre.val, Lev.property.inf Pre.property⟩
  have hGuard (m : Fin 3) (y : K) :
      Guard.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params) ↔
        y.val.length = (k + 1 : ℕ) ∧
          (w.restrict k m).rawPrefix k = y.val.rawPrefix k := by
    have hp : (w.restrict k m).rawPrefix k = w.rawPrefix k := by
      apply Node.restrictionValue_rawPrefix w (some (k, m)) k
      change (k : Ordinal.{u}) < (w.restrict k m).length
      rw [hshape.2.2 m]
      exact_mod_cast Nat.lt_succ_self k
    change (Lev.val ⊓ Pre.val).Realize _ ↔ _
    rw [Formula.realize_inf]
    change (y.val.length = (k + 1 : ℕ) ∧ (params j).EqualPrefix k y.val) ↔ _
    rw [show params j = q.val from hj, Node.EqualPrefix, hqp, hp]
  have exitDef (m : Fin 3) :
      ∃ F G : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
        ((w.restrict k m).SiblingLess y.val ↔
          F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params)) ∧
        (y.val.SiblingLess (w.restrict k m) ↔
          G.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params)) := by
    rcases hrec m with ⟨_, hr, hp⟩ | ⟨_, hn, a, hp, ha, hmin⟩ | ⟨_, _, hn, hmax⟩
    · exact namedRel .siblingLess _ (hnames k le_rfl m hr)
    · have haP : a.val ∈ P.map Subtype.val := by
        have he : d m = a := by simp [d, hp]
        exact List.mem_map.mpr ⟨d m, hd m, congrArg Subtype.val he⟩
      obtain ⟨E, hE⟩ := namedEq a.val haP
      obtain ⟨D, _, hD⟩ := namedRel .siblingLess a.val haP
      let F : QFFormula Unit (Fin (P.map Subtype.val).length) :=
        ⟨E.val ⊔ D.val, E.property.sup D.property⟩
      have hF (y : K) : (w.restrict k m).SiblingLess y.val ↔
          F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params) := by
        change _ ↔ (E.val ⊔ D.val).Realize _
        rw [Formula.realize_sup]
        rw [← hE y, ← (hD y).1]
        constructor
        · intro hy
          rcases hmin y hy with he | he
          · exact Or.inl (congrArg Subtype.val he.symm)
          · exact Or.inr he
        · rintro (he | he)
          · exact he ▸ ha
          · exact Node.siblingLess_trans ha he
      refine ⟨F, ⟨Guard.val ⊓ F.val.not, Guard.property.inf F.property.not⟩, fun y ↦ ?_⟩
      refine ⟨hF y, ?_⟩
      rw [reverse (hshape.2.2 m) hn y]
      rw [Formula.realize_inf, Formula.realize_not]
      rw [hGuard m y, ← hF y]
    · refine ⟨bot, Guard, fun y ↦ ⟨iff_of_false (hmax y) id, ?_⟩⟩
      rw [reverse (hshape.2.2 m) hn y, ← hGuard m y]
      simp only [hmax y, not_false_eq_true, and_true]
  have siblingDef (s : RestrictionIndex) :
      ∃ F G : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
        ((w.restrictionValue s).SiblingLess y.val ↔
          F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params)) ∧
        (y.val.SiblingLess (w.restrictionValue s) ↔
          G.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) params)) := by
    by_cases hfinite : ∃ n : ℕ, (w.restrictionValue s).length = (n + 1 : ℕ)
    · obtain ⟨n, hn⟩ := hfinite
      rcases lt_trichotomy n k with hnk | rfl | hkn
      · rw [Node.restrictionValue_of_finite_length w s n hn]
        exact namedRel .siblingLess _ (hnames n hnk.le _ (hk.2 n hnk _))
      · rw [Node.restrictionValue_of_finite_length w s n hn]
        exact exitDef _
      · refine ⟨bot, bot, fun y ↦ ?_⟩
        have hi : (n : Ordinal.{u}) < (w.restrictionValue s).length := by
          rw [hn]; exact_mod_cast Nat.lt_succ_self n
        have hp := excluded s n hkn hi y
        have hno : ¬ (w.restrictionValue s).SiblingLess y.val ∧
            ¬ y.val.SiblingLess (w.restrictionValue s) := by
          constructor
          · rintro ⟨j, hj, hj', hp', _⟩
            have he : j = n := by
              have : j + 1 = n + 1 :=
                Nat.cast_injective (R := Ordinal.{u}) (hj.symm.trans hn)
              omega
            subst j
            exact hp hp'
          · rintro ⟨j, hj, hj', hp', _⟩
            have he : j = n := by
              have : j + 1 = n + 1 :=
                Nat.cast_injective (R := Ordinal.{u}) (hj'.symm.trans hn)
              omega
            subst j
            exact hp hp'.symm
        exact ⟨iff_of_false hno.1 id, iff_of_false hno.2 id⟩
    · refine ⟨bot, bot, fun y ↦ ?_⟩
      exact ⟨iff_of_false (fun ⟨n, hn, _⟩ ↦ hfinite ⟨n, hn⟩) id,
        iff_of_false (fun ⟨n, _, hn, _⟩ ↦ hfinite ⟨n, hn⟩) id⟩
  intro s hs
  obtain ⟨a, rfl⟩ : ∃ a : RestrictionIndex, s = w.restrictionValue a := by
    rcases hs with rfl | ⟨i, m, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some (i, m), rfl⟩
  exact ⟨prefixDef a, siblingDef a⟩

end Paper.Tree
