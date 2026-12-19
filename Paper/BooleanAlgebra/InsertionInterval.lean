import Paper.BooleanAlgebra.CompletionInterval
import Paper.BooleanAlgebra.CoproductInterval
import Paper.BooleanAlgebra.Insertion
import Paper.BooleanAlgebra.Interval
import Paper.BooleanAlgebra.IntervalSplit
import Paper.BooleanAlgebra.CoproductCongr
import Paper.BooleanAlgebra.CompletionCongr
import Paper.BooleanAlgebra.IntervalNested
import Paper.BooleanAlgebra.IntervalProduct

/-!
# Restricting an insertion to an old interval

Source: Lemma 7.19 (Restriction of an insertion), Section 7.6, pp. 55–56 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The interval is taken below the image of the old element under the specified old map.
In the positive case, the existing positive insertion formula is applied inside the
relative complete Boolean algebra `C ↾ c`. This specifies both its complete carrier
and its map from the old interval, without choosing a new dense subalgebra.
-/

universe u

namespace Paper

/-- Restriction of an insertion to a positive old interval, Lemma 7.19.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Section 7.6, pp. 55–56.
The parameters `p` contain the standing hypotheses of Definition 7.1: a complete ccc
old algebra with its specified dense subalgebra, a nontrivial Knaster inserted algebra,
its generating set, and the chosen maximal family. Put `v = c ⊓ p.element`, regarded
as an element of `C ↾ c`.

The first conjunct says that, when `v = 0`, the old map identifies the unchanged
interval with the interval in the result. The second says that, when `v > 0`, that
resulting interval and its old map are the positive insertion formula (2) applied to
`C ↾ c` below `v`. The codomain uses the existing chosen coproduct and completion.
An order isomorphism between Boolean algebras preserves all Boolean operations and,
between complete algebras, all joins and meets.

Proof: If `p.element = 0`, Definition 7.1 is idle and its old map is the identity.
Otherwise put `K = (C ↾ p.element) * G`. The old image of `c` has coordinates
`(c ⊓ p.elementᶜ, v)` in the product of the complementary interval and the completion
of `K`. The interval below a product element is the product of the two coordinate
intervals. Flattening the nested old interval gives `C ↾ (c ⊓ p.elementᶜ)` as its
first coordinate.

If `v = 0`, the second coordinate interval is trivial, and disjointness gives
`c ⊓ p.elementᶜ = c`. The old map is therefore the displayed isomorphism on this
interval. If `v > 0`, the relative complement of `v` inside `C ↾ c` is
`c ⊓ p.elementᶜ`. The restricted-coproduct lemma identifies `K ↾ v` with
`(C ↾ v) * G`: it includes the old interval and sends `g` to `v ⊓ g`. The rectangle
test proves injectivity and the projected coproduct generators prove surjectivity.
The old interval `K ↾ v` is dense in the interval below its image in the completion
of `K`. Completion-interval compatibility and uniqueness of completion therefore
identify this completed coordinate with the chosen completion of the coproduct used
by insertion inside `C ↾ c`; the nested interval `(C ↾ c) ↾ v` is canonically
`C ↾ v`. Each old `a ≤ c` has coordinates `a ⊓ (c ⊓ p.elementᶜ)` and `a ⊓ v`,
with the latter passed through the old coproduct and completion embeddings. These are
exactly `positiveInsertionOld (BooleanInterval c) G v a`, giving the required map
compatibility as well as the isomorphism of the complete carriers.
-/
theorem booleanInsertion_interval {C G : Type u}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) (c : C) (hc : ⊥ < c) :
    let I := booleanInsertion p
    let v : BooleanInterval c := ⟨c ⊓ p.element, inf_le_left⟩
    (c ⊓ p.element = ⊥ →
      ∃ e : BooleanInterval c ≃o BooleanInterval (I.old c),
        ∀ a : BooleanInterval c, (e a : I.Carrier) = I.old (a : C)) ∧
      (⊥ < c ⊓ p.element →
        ∃ e : BooleanInterval (I.old c) ≃o
            positiveInsertionCarrier (BooleanInterval c) G v,
          ∀ a : BooleanInterval c,
            e ⟨I.old (a : C), OrderHomClass.monotone I.old a.property⟩ =
              positiveInsertionOld (BooleanInterval c) G v a) := by
  classical
  dsimp only
  by_cases hu : p.element = ⊥
  · rw [booleanInsertion, dite_eq_left hu]
    constructor
    · intro _
      exact ⟨OrderIso.refl _, fun _ ↦ rfl⟩
    · intro hv
      simp [hu] at hv
  · rw [booleanInsertion, dite_eq_right hu]
    let O := positiveInsertionOldHom C G p.element
    let K := insertionCoproduct C G p.element
    let J := insertionCompletion C G p.element
    let v : BooleanInterval c := ⟨c ⊓ p.element, inf_le_left⟩
    change (c ⊓ p.element = ⊥ →
      ∃ e : BooleanInterval c ≃o BooleanInterval (O c),
        ∀ a : BooleanInterval c, (e a : positiveInsertionCarrier C G p.element) = O a) ∧
      (⊥ < c ⊓ p.element →
        ∃ e : BooleanInterval (O c) ≃o positiveInsertionCarrier (BooleanInterval c) G v,
          ∀ a : BooleanInterval c,
            e ⟨O a, OrderHomClass.monotone O a.property⟩ =
              positiveInsertionOld (BooleanInterval c) G v a)
    let S := booleanInterval_prod (O c).1 (O c).2
    constructor
    · intro hv
      have hcu : c ⊓ p.elementᶜ = c := by
        calc
          c ⊓ p.elementᶜ = (c ⊓ p.element) ⊔ (c ⊓ p.elementᶜ) := by rw [hv, bot_sup_eq]
          _ = c := sup_inf_inf_compl
      have hcz : (O c).2 = ⊥ := by
        change J.embedding (K.inclusion false ⟨c ⊓ p.element, inf_le_right⟩) = ⊥
        have he : (⟨c ⊓ p.element, inf_le_right⟩ : BooleanInterval p.element) = ⊥ :=
          Subtype.ext hv
        rw [he, map_bot, map_bot]
      let T : BooleanInterval (O c).1 ≃o BooleanInterval c :=
        { toFun := fun a ↦ ⟨a.val.val, by
            have h : a.val.val ≤ c ⊓ p.elementᶜ := a.property
            exact h.trans inf_le_left⟩
          invFun := fun a ↦ ⟨⟨a, a.property.trans (by
            rw [← hcu]
            exact inf_le_right)⟩, by
              change (a : C) ≤ c ⊓ p.elementᶜ
              rw [hcu]
              exact a.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hz (z : BooleanInterval (O c).2) : z = ⊥ := by
        apply le_antisymm
        · change (z : J.Carrier) ≤ ⊥
          have hz' : (z : J.Carrier) ≤ (O c).2 := z.property
          exact hz'.trans hcz.le
        · exact bot_le
      let R : BooleanInterval c ≃o
          BooleanInterval (O c).1 × BooleanInterval (O c).2 :=
        { toFun := fun a ↦ (T.symm a, ⊥)
          invFun := fun a ↦ T a.1
          left_inv := fun a ↦ T.apply_symm_apply a
          right_inv := fun a ↦ Prod.ext (T.symm_apply_apply a.1) (hz a.2).symm
          map_rel_iff' := by
            intro a b
            change (T.symm a ≤ T.symm b ∧ (⊥ : BooleanInterval (O c).2) ≤ ⊥) ↔ a ≤ b
            simp only [T.symm.le_iff_le, le_refl, and_true] }
      refine ⟨R.trans S.symm, ?_⟩
      intro a
      apply Prod.ext
      · apply Subtype.ext
        change (a : C) = (a : C) ⊓ p.elementᶜ
        apply (inf_eq_left.mpr _).symm
        exact a.property.trans (by rw [← hcu]; exact inf_le_right)
      · change (⊥ : J.Carrier) = J.embedding
          (K.inclusion false ⟨(a : C) ⊓ p.element, inf_le_right⟩)
        have ha : (a : C) ⊓ p.element = ⊥ :=
          le_antisymm (hv ▸ inf_le_inf_right p.element a.property) bot_le
        have he : (⟨(a : C) ⊓ p.element, inf_le_right⟩ : BooleanInterval p.element) = ⊥ :=
          Subtype.ext ha
        rw [he, map_bot, map_bot]
    · intro hv
      have : Nontrivial G := p.nontrivial
      let L := insertionCoproduct C G (c ⊓ p.element)
      let R := insertionCoproduct (BooleanInterval c) G v
      let D := insertionCompletion (BooleanInterval c) G v
      let kv : K.Carrier := K.inclusion false ⟨c ⊓ p.element, inf_le_right⟩
      obtain ⟨t, ht, _⟩ := booleanCoproduct_interval_iso
        p.element (c ⊓ p.element) hv inf_le_right K L
      let factorE : ∀ i, insertionFactor (BooleanInterval c) G v i ≃o
          insertionFactor C G (c ⊓ p.element) i := by
        intro i
        cases i
        · exact booleanInterval_nested v
        · exact OrderIso.refl G
      obtain ⟨q, hq⟩ := booleanCoproduct_congr R L factorE
      let E : R.Carrier ≃o BooleanInterval kv := q.trans t
      have hcomp := booleanCompletion_interval.{u, u, u} K.Carrier J kv
      let Cb : BooleanCompletionData (BooleanInterval kv) :=
        { Carrier := BooleanInterval (J.embedding kv)
          completeBooleanAlgebra := inferInstance
          embedding := booleanIntervalEmbeddingHom J kv
          embedding_injective := hcomp.1
          orderDense := hcomp.2.1 }
      obtain ⟨F, hF⟩ := booleanCompletion_congr Cb D E.symm
      have hvc : ((vᶜ : BooleanInterval c) : C) = c ⊓ p.elementᶜ := by
        change c ⊓ (c ⊓ p.element)ᶜ = c ⊓ p.elementᶜ
        rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
      let X : BooleanInterval (O c).1 ≃o BooleanInterval (vᶜ : BooleanInterval c) :=
        { toFun := fun a ↦ ⟨⟨a.val.val, by
            have h : a.val.val ≤ c ⊓ p.elementᶜ := a.property
            exact h.trans inf_le_left⟩, by
              change a.val.val ≤ ((vᶜ : BooleanInterval c) : C)
              rw [hvc]
              exact a.property⟩
          invFun := fun a ↦ ⟨⟨a.val.val, by
            have h : a.val.val ≤ ((vᶜ : BooleanInterval c) : C) := a.property
            rw [hvc] at h
            exact h.trans inf_le_right⟩, by
              change a.val.val ≤ c ⊓ p.elementᶜ
              rw [← hvc]
              exact a.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      let P : BooleanInterval (O c).1 × BooleanInterval (O c).2 ≃o
          positiveInsertionCarrier (BooleanInterval c) G v :=
        { toEquiv := X.toEquiv.prodCongr F.toEquiv
          map_rel_iff' := by
            intro a b
            exact and_congr X.le_iff_le F.le_iff_le }
      refine ⟨S.trans P, ?_⟩
      intro a
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        change (a : C) ⊓ p.elementᶜ = (a : C) ⊓ ((vᶜ : BooleanInterval c) : C)
        rw [hvc, ← inf_assoc, inf_eq_left.mpr a.property]
      · let b : BooleanInterval v := ⟨a ⊓ v, inf_le_right⟩
        change F ⟨(O (a : C)).2, (OrderHomClass.monotone O a.property).2⟩ =
          D.embedding (R.inclusion false b)
        have h := hF (E (R.inclusion false b))
        rw [E.symm_apply_apply] at h
        rw [← h]
        congr 1
        apply Subtype.ext
        change J.embedding (K.inclusion false ⟨(a : C) ⊓ p.element, inf_le_right⟩) =
          J.embedding (t (q (R.inclusion false b)))
        rw [hq false b, ht (factorE false b)]
        congr 2
        apply Subtype.ext
        change (a : C) ⊓ p.element = (a : C) ⊓ (c ⊓ p.element)
        rw [← inf_assoc, inf_eq_left.mpr a.property]

end Paper
