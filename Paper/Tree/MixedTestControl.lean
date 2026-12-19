import Paper.Tree.TermNormalForm
import Paper.Tree.QuantifierFreeType

/-!
# Joint singleton types from normalized mixed tests

Source: Lemma 4.14, pages 29–30, final atomic-test argument, and Definition 3.6,
page 13, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

open FirstOrder.Language FirstOrder.Language.Structure

/-- It suffices to control equality and both orientations of binary relation tests
between `w` or a single restriction of `w` and a term on the varying singleton.
Source: Lemma 4.14, pages 29–30.

Proof: Every joint term is the root, a name, or one restriction of a name, uniformly
in the assignment. Root terms and terms on the varying name are terms in the singleton
language; every other term has a fixed value equal to `w` or a restriction of `w`.
Equality of singleton types handles every atomic test whose terms are all of the
first kind. Fixed-only tests agree identically. Each mixed equality or binary relation
test is a hypothesis, and unary relations have no mixed case. Induction on
quantifier-free formulas, using implication and falsum, gives equality of joint types.
No cut closure, nonemptiness of the label set, or distinctness of parameters is needed. -/
theorem qftpOverList_controls_of_mixed_tests {L : Set (Ordinal.{u})} {I : Paper.Tree L}
    (w x x' : I.Node) (P : List I.Node)
    (h : qftpOverList (fun _ : Unit ↦ x) P = qftpOverList (fun _ : Unit ↦ x') P)
    (hmixed : ∀ s : I.Node, (s = w ∨ ∃ i m, s = w.restrict i m) →
      ∀ t : language.Term ((Unit ⊕ Fin P.length) ⊕ Fin 0),
        let y := t.realize (Sum.elim (Sum.elim (fun _ : Unit ↦ x) P.get) default)
        let y' := t.realize (Sum.elim (Sum.elim (fun _ : Unit ↦ x') P.get) default)
        (s = y ↔ s = y') ∧ ∀ r : RelationSymbol 2,
          (RelMap (L := language) r ![s, y] ↔ RelMap (L := language) r ![s, y']) ∧
          (RelMap (L := language) r ![y, s] ↔ RelMap (L := language) r ![y', s])) :
    qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x)) =
      qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x')) := by
  let C := (Unit ⊕ Fin P.length) ⊕ Fin 0
  let J := ((Unit ⊕ Unit) ⊕ Empty) ⊕ Fin 0
  let B (z : I.Node) : C → I.Node :=
    Sum.elim (Sum.elim (fun _ : Unit ↦ z) P.get) default
  let A (z : I.Node) : J → I.Node :=
    Sum.elim (Sum.elim (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ z))
      (fun e : Empty ↦ e.elim)) default
  have pure_equal (t t' : language.Term C) :
      (t.realize (B x) = t'.realize (B x) ↔
        t.realize (B x') = t'.realize (B x')) := by
    let φ : QFFormula Unit (Fin P.length) :=
      ⟨t.bdEqual t', (BoundedFormula.IsAtomic.equal t t').isQF⟩
    have hφ : φ ∈ qftpOverList (fun _ : Unit ↦ x) P ↔
        φ ∈ qftpOverList (fun _ : Unit ↦ x') P := by rw [h]
    exact hφ
  have pure_rel {n : ℕ} (r : RelationSymbol n) (ts : Fin n → language.Term C) :
      (RelMap (L := language) r (fun i ↦ (ts i).realize (B x)) ↔
        RelMap (L := language) r (fun i ↦ (ts i).realize (B x'))) := by
    let φ : QFFormula Unit (Fin P.length) :=
      ⟨Relations.boundedFormula (L := language) r ts, (BoundedFormula.IsAtomic.rel r ts).isQF⟩
    have hφ : φ ∈ qftpOverList (fun _ : Unit ↦ x) P ↔
        φ ∈ qftpOverList (fun _ : Unit ↦ x') P := by rw [h]
    exact hφ
  have classify (t : language.Term J) :
      (∃ s : I.Node, (s = w ∨ ∃ i m, s = w.restrict i m) ∧
        t.realize (A x) = s ∧ t.realize (A x') = s) ∨
      ∃ t' : language.Term C,
        t.realize (A x) = t'.realize (B x) ∧
        t.realize (A x') = t'.realize (B x') := by
    rcases term_realize_normal_form I t with hr | ⟨a, ha⟩ | ⟨a, i, m, ha⟩
    · exact Or.inr ⟨.func .root Fin.elim0, hr _, hr _⟩
    · rcases a with (((a | a) | a) | a)
      · exact Or.inl ⟨w, Or.inl rfl, ha _, ha _⟩
      · exact Or.inr ⟨.var (.inl (.inl ())), ha _, ha _⟩
      · exact a.elim
      · exact Fin.elim0 a
    · rcases a with (((a | a) | a) | a)
      · exact Or.inl ⟨w.restrict i m, Or.inr ⟨i, m, rfl⟩, ha _, ha _⟩
      · exact Or.inr
          ⟨.func (.restrict i m) (fun _ ↦ .var (.inl (.inl ()))), ha _, ha _⟩
      · exact a.elim
      · exact Fin.elim0 a
  have equal (t t' : language.Term J) :
      (t.realize (A x) = t'.realize (A x) ↔
        t.realize (A x') = t'.realize (A x')) := by
    rcases classify t with ⟨s, hs, ht, ht'⟩ | ⟨u, ht, ht'⟩ <;>
      rcases classify t' with ⟨s', hs', hu, hu'⟩ | ⟨u', hu, hu'⟩ <;>
      rw [ht, ht', hu, hu']
    · exact (hmixed s hs u').1
    · constructor
      · intro he
        exact ((hmixed s' hs' u).1.mp he.symm).symm
      · intro he
        exact ((hmixed s' hs' u).1.mpr he.symm).symm
    · exact pure_equal u u'
  have unary (r : RelationSymbol 1) (ts : Fin 1 → language.Term J) :
      (RelMap (L := language) r (fun i ↦ (ts i).realize (A x)) ↔
        RelMap (L := language) r (fun i ↦ (ts i).realize (A x'))) := by
    have one (a : Fin 1 → I.Node) : a = fun _ ↦ a 0 := by
      funext i
      exact congrArg a (Subsingleton.elim i 0)
    rw [one (fun i ↦ (ts i).realize (A x)),
      one (fun i ↦ (ts i).realize (A x'))]
    rcases classify (ts 0) with ⟨s, hs, ht, ht'⟩ | ⟨t, ht, ht'⟩ <;> rw [ht, ht']
    exact pure_rel r (fun _ ↦ t)
  have binary (r : RelationSymbol 2) (ts : Fin 2 → language.Term J) :
      (RelMap (L := language) r (fun i ↦ (ts i).realize (A x)) ↔
        RelMap (L := language) r (fun i ↦ (ts i).realize (A x'))) := by
    have two (a : Fin 2 → I.Node) : a = ![a 0, a 1] := by
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    rw [two (fun i ↦ (ts i).realize (A x)),
      two (fun i ↦ (ts i).realize (A x'))]
    rcases classify (ts 0) with ⟨s, hs, ht, ht'⟩ | ⟨t, ht, ht'⟩ <;>
      rcases classify (ts 1) with ⟨s', hs', hu, hu'⟩ | ⟨u, hu, hu'⟩ <;>
      rw [ht, ht', hu, hu']
    · exact (hmixed s hs u).2 r |>.1
    · exact (hmixed s' hs' t).2 r |>.2
    · simpa only [two (fun i ↦ (![t, u] i).realize (B x)),
        two (fun i ↦ (![t, u] i).realize (B x')), Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.cons_val_one] using pure_rel r ![t, u]
  have atomic (φ : language.Formula ((Unit ⊕ Unit) ⊕ Empty)) (hφ : φ.IsAtomic) :
      (φ.Realize (Sum.elim (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x))
        (fun e : Empty ↦ e.elim)) ↔
      φ.Realize (Sum.elim (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x'))
        (fun e : Empty ↦ e.elim))) := by
    cases hφ with
    | equal t t' => exact equal t t'
    | rel r ts =>
        cases r with
        | finiteLevel n => exact unary (.finiteLevel n) ts
        | omegaLevel => exact unary .omegaLevel ts
        | initialSegment => exact binary .initialSegment ts
        | equalPrefix i => exact binary (.equalPrefix i) ts
        | siblingLess => exact binary .siblingLess ts
        | successor i m => exact binary (.successor i m) ts
  ext φ
  have aux : ∀ ψ : language.Formula ((Unit ⊕ Unit) ⊕ Empty), ψ.IsQF →
      (ψ.Realize (Sum.elim (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x))
        (fun e : Empty ↦ e.elim)) ↔
      ψ.Realize (Sum.elim (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x'))
        (fun e : Empty ↦ e.elim))) := by
    intro ψ hψ
    induction hψ with
    | falsum => rfl
    | of_isAtomic hψ => exact atomic _ hψ
    | imp _ _ ih ih' => exact imp_congr ih ih'
  exact aux φ.val φ.property

end Paper.Tree
