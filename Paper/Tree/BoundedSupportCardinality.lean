import Paper.Tree.TaggedSumSupport
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Counting raw nodes with bounded scalar support

This is the label-record count used after Definition 4.11, page 27 of
`literature/nonfree_tree_algebra_lecture.pdf`. It applies before any tree-membership
or stationary-branch conditions are imposed.
-/

universe u

namespace Paper.RawNode

/-- Raw nodes with all scalar labels below a positive ordinal `β` have cardinality
at most any infinite cardinal `κ` that bounds the alphabet and satisfies `κ ^ ℵ₀ = κ`.

Source: the countable label-record argument after Definition 4.11, page 27 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: record the root separately. Record a terminal by its number of triples, its
triple labels padded with zero to a sequence, and its final scalar. Record a branch
by its sequence of triple labels, with a separate constructor marker. These records
recover every node. A triple has at most `κ ^ 3 ≤ κ` choices, a sequence at most
`κ ^ ℵ₀ = κ` choices, and finite products and sums of these bounds are at most `κ`.
-/
theorem cardinal_boundedSupport_le (L : Set (Ordinal.{u})) (β : Ordinal.{u})
    (hβ : 0 < β) (κ : Cardinal.{u + 1})
    (hB : Cardinal.mk (Set.Iio β) ≤ κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hpow : κ ^ Cardinal.aleph0 = κ) :
    Cardinal.mk {v : RawNode L // v.scalarSupport ⊆ Set.Iio β} ≤ κ := by
  classical
  let B := Set.Iio β
  let T := Fin 3 → B
  let S := ℕ → T
  let C := Unit ⊕ ((ℕ × S × B) ⊕ S)
  let z : B := ⟨0, hβ⟩
  let enc : {v : RawNode L // v.scalarSupport ⊆ Set.Iio β} → C := fun v ↦
    match v with
    | ⟨.root, _⟩ => Sum.inl ()
    | ⟨.terminal ts a, h⟩ => Sum.inr (Sum.inl (ts.length,
        (fun n m ↦ if hn : n < ts.length then
          ⟨(ts[n] m).val, h (Or.inr ⟨ts[n], List.getElem_mem hn, m, rfl⟩)⟩
        else z), ⟨a.val, h (Or.inl rfl)⟩))
    | ⟨.branch f, h⟩ => Sum.inr (Sum.inr
        (fun n m ↦ ⟨(f n m).val, h ⟨n, m, rfl⟩⟩))
  have hinj : Function.Injective enc := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ he
    apply Subtype.ext
    change v = w
    dsimp only [enc, C] at he
    cases v with
    | root => cases w <;> simp_all
    | terminal ts a =>
      cases w with
      | root => simp_all
      | branch f => simp_all
      | terminal us b =>
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he
        obtain ⟨hlen, hf, ha⟩ := he
        have hab : a = b := Subtype.ext (congrArg (fun x : B ↦ x.val) ha)
        have hts : ts = us := by
          apply List.ext_getElem hlen
          intro n hn hn'
          apply DFunLike.ext
          intro m
          apply Subtype.ext
          have hm := congrArg Subtype.val (congrFun (congrFun hf n) m)
          simpa only [dite_eq_left hn, dite_eq_left hn'] using hm
        cases hts
        cases hab
        rfl
    | branch f =>
      cases w with
      | root => simp_all
      | terminal us b => simp_all
      | branch g =>
        simp only [Sum.inr.injEq] at he
        congr 1
        funext n
        apply DFunLike.ext
        intro m
        exact Subtype.ext (congrArg (fun x : B ↦ x.val) (congrFun (congrFun he n) m))
  have hT : Cardinal.mk T ≤ κ := by
    calc
      Cardinal.mk T = Cardinal.mk B ^ (3 : Cardinal) := by
        simp [T]
      _ ≤ κ ^ (3 : Cardinal) := Cardinal.power_le_power_right hB
      _ ≤ κ := Cardinal.power_nat_le hκ
  have hS : Cardinal.mk S ≤ κ := by
    calc
      Cardinal.mk S = Cardinal.mk T ^ Cardinal.aleph0 := by
        simp [S]
      _ ≤ κ ^ Cardinal.aleph0 := Cardinal.power_le_power_right hT
      _ = κ := hpow
  have hC : Cardinal.mk C ≤ κ := by
    simp only [C, Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_unit, Cardinal.mk_nat,
      Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.lift_one, Cardinal.lift_aleph0]
    exact Cardinal.add_le_of_le hκ (Cardinal.one_le_aleph0.trans hκ)
      (Cardinal.add_le_of_le hκ
        (Cardinal.mul_le_of_le hκ hκ (Cardinal.mul_le_of_le hκ hS hB)) hS)
  exact (Cardinal.mk_le_of_injective hinj).trans hC

end Paper.RawNode
