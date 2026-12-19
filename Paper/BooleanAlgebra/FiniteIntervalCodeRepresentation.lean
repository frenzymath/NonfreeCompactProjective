import Paper.BooleanAlgebra.Interval
import Paper.BooleanAlgebra.CodeRepresentation
import Paper.BooleanAlgebra.FiniteExpansion
import Paper.BooleanAlgebra.DenseSubalgebra
import Paper.Codes.IntervalFiniteCoding
import Paper.BooleanAlgebra.IntervalCodeTerms

/-!
# Finite ordinary representations on positive intervals

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 7.17,
pp. 54–55.  The statement records the finite-alphabet enlargement by
three fresh symbols (two unary symbols for the old and relative forms and
one binary symbol for the case where the interval bound already belongs to
the old algebra); unused fresh symbols are harmless.
-/

universe u v w

namespace Paper

/--
If a dense Boolean subalgebra has an ordinary representation by finite codes,
then every positive relative interval has a dense Boolean subalgebra with an
ordinary representation by finite codes over the same tree.

The output alphabet is allowed to be a finite extension of the input alphabet:
`embed` identifies the old symbols, while `fresh` lists three distinct symbols
with arities `1`, `1`, and `2`.  This records the fresh unary wrappers used when
the interval bound is outside the old algebra and the fresh binary wrapper used
when it is inside.  The conclusion does not require the output code assignment
to be defined on the ambient algebra, only on the dense subalgebra itself,
which is the representation notion used in the lemma.

Source: Lemma 7.17 of `literature/nonfree_tree_algebra_lecture.pdf`, pp. 54–55.
Proof: Fix `c > 0`.  The old elements below `c` are dense in the relative
interval by density of the original subalgebra.  If `c` is old, use the old
interval below `c`; code an element `a` by a fresh binary symbol applied to the
codes of `c` and `a`.  Translate interval terms by replacing the relative unit
with `c` and relative complements by `c ∧ ¬·`; structural induction preserves
values, and selecting the corresponding subcode slots preserves similarity, so
ordinariness transfers from the old representation.  If `c` is not old, let
`U` be the old elements below `c` and take the union of `U` with
`{c ∧ ¬a | a ∈ U}`.  This is closed under relative Boolean operations, is dense,
and the two displayed forms are disjoint; code the forms with the two fresh
unary symbols.  In a signed cell, a negative sign exchanges the two forms.
With at least one old-form factor the cell is the old expression
`(⋀ aᵢ) ∧ ¬(⋁ bⱼ)`, while a cell containing only relative-form factors is
nonzero, since otherwise `c` would be an old element.  Similar new code tuples
therefore reduce to similar old code tuples, and the ordinary property of the
old representation transfers every cell zero test.  The Boolean cell expansion
then transfers all Boolean equations.  The empty tuple and all degenerate
finite meets and joins are included by the stated conventions.
-/
theorem finite_interval_code_representation
    {L : Set (Ordinal.{u})} {I : Tree L}
    {X : CodeAlphabet.{v}} {C : Type w} [BooleanAlgebra C]
    (A : BooleanSubalgebra C) (hA : IsDenseSubalgebra A)
    (ρ : CodeRepresentation.Assignment I X A)
    (hρ : CodeRepresentation.IsOrdinary ρ)
    (hρfin : ∀ a : A, (ρ a).IsFinite)
    (c : C) (hc : ⊥ < c) :
    ∃ (D : BooleanSubalgebra (BooleanInterval c))
      (Y : CodeAlphabet.{v})
      (embed : X.Symbol → Y.Symbol) (fresh : Fin 3 → Y.Symbol)
      (σ : CodeRepresentation.Assignment I Y D),
      Function.Injective embed ∧
        Function.Injective fresh ∧
        (∀ x i, embed x ≠ fresh i) ∧
        (∀ x, Y.arity (embed x) = X.arity x) ∧
        Y.arity (fresh 0) = 1 ∧
        Y.arity (fresh 1) = 1 ∧
        Y.arity (fresh 2) = 2 ∧
        (∀ y, (∃ x, embed x = y) ∨ ∃ i, fresh i = y) ∧
        IsDenseSubalgebra D ∧
        CodeRepresentation.IsOrdinary σ ∧
        (∀ d : D, (σ d).IsFinite) := by
  classical
  let D := IntervalCodeTerms.subalgebra A c
  let Y := IntervalFiniteCoding.alphabet X
  have hex (a : A) : ∃ t : FiniteCode X I.Node, ρ a = Code.finite t := by
    cases h : ρ a with
    | finite t => exact ⟨t, rfl⟩
    | countable t => simpa [h, Code.IsFinite] using hρfin a
  choose r hr using hex
  have ordinary {n : Nat} (x y : Fin n → A)
      (h : CodeTupleSimilarFin (fun i ↦ Code.finite (r (x i)))
        (fun i ↦ Code.finite (r (y i)))) (t t' : FiniteBooleanTerm n) :
      t.eval x = t'.eval x ↔ t.eval y = t'.eval y := by
    apply hρ x y
    simpa only [hr] using h
  suffices ∃ σ : CodeRepresentation.Assignment I Y D,
      CodeRepresentation.IsOrdinary σ ∧ ∀ d : D, (σ d).IsFinite by
    obtain ⟨σ, hσ, hfin⟩ := this
    refine ⟨D, Y, Sum.inl, Sum.inr, σ, Sum.inl_injective, Sum.inr_injective,
      ?_, ?_, ?_, ?_, ?_, ?_, IntervalCodeTerms.dense_of_contains A hA c D ?_, hσ, hfin⟩
    · intro x i h
      cases h
    · intro x
      rfl
    · rfl
    · rfl
    · rfl
    · intro y
      cases y with
      | inl x => exact Or.inl ⟨x, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · intro a ha hac
      exact ⟨false, ⟨a, ha⟩, hac, rfl⟩
  by_cases hca : c ∈ A
  · let old (d : D) : A :=
      ⟨((d : BooleanInterval c) : C),
        (IntervalCodeTerms.mem_subalgebra_iff_of_mem A c hca d.val).mp d.property⟩
    let ac : A := ⟨c, hca⟩
    let args (d : D) : Fin (IntervalFiniteCoding.freshArity 2) → FiniteCode X I.Node :=
      fun j ↦ if j = 0 then r ac else r (old d)
    let σ : CodeRepresentation.Assignment I Y D := fun d ↦ IntervalFiniteCoding.wrap 2 (args d)
    refine ⟨σ, ?_, fun _ ↦ True.intro⟩
    intro n x y hs t t'
    cases n with
    | zero =>
      have hxy : x = y := Subsingleton.elim _ _
      rw [hxy]
    | succ n =>
      let pick : Fin (n + 1 + 1) → Fin (n + 1) := Fin.cases 0 id
      let child : Fin (n + 1 + 1) → Fin (IntervalFiniteCoding.freshArity 2) :=
        Fin.cases 0 (fun _ ↦ 1)
      have hsim := IntervalFiniteCoding.similar_extract (fun _ : Fin (n + 1) ↦ 2)
        (fun i ↦ args (x i)) (fun i ↦ args (y i)) hs pick child
      let xx : Fin (n + 1 + 1) → A := Fin.cons ac (fun i ↦ old (x i))
      let yy : Fin (n + 1 + 1) → A := Fin.cons ac (fun i ↦ old (y i))
      have hsim' : CodeTupleSimilarFin (fun j ↦ Code.finite (r (xx j)))
          (fun j ↦ Code.finite (r (yy j))) := by
        convert hsim using 1 <;> funext j <;> refine Fin.cases ?_ (fun i ↦ ?_) j <;>
          simp [args, pick, child, xx, yy]
      have ho := ordinary xx yy hsim' (IntervalCodeTerms.relative t)
        (IntervalCodeTerms.relative t')
      have eval (z : Fin (n + 1) → D) (s : FiniteBooleanTerm (n + 1)) :
          (((s.eval z : D) : BooleanInterval c) : C) =
            (((IntervalCodeTerms.relative s).eval
              (Fin.cons ac (fun i ↦ old (z i))) : A) : C) := by
        simp only [← BooleanSubalgebra.subtype_apply, BooleanTerm.eval_hom]
        simp only [BooleanSubalgebra.subtype_apply]
        have hvals : (fun i : Fin (n + 1 + 1) ↦
            (((Fin.cons (α := fun _ ↦ A) ac (fun j ↦ old (z j))) i : A) : C)) =
            Fin.cons c (fun i ↦ ((z i : BooleanInterval c) : C)) := by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
        rw [hvals]
        exact IntervalCodeTerms.relative_eval c (fun i ↦ (z i : BooleanInterval c)) s
      have hx (s s' : FiniteBooleanTerm (n + 1)) :
          s.eval x = s'.eval x ↔
            (IntervalCodeTerms.relative s).eval xx =
              (IntervalCodeTerms.relative s').eval xx := by
        rw [← Subtype.val_inj, ← Subtype.val_inj, eval, eval, Subtype.val_inj]
      have hy (s s' : FiniteBooleanTerm (n + 1)) :
          s.eval y = s'.eval y ↔
            (IntervalCodeTerms.relative s).eval yy =
              (IntervalCodeTerms.relative s').eval yy := by
        rw [← Subtype.val_inj, ← Subtype.val_inj, eval, eval, Subtype.val_inj]
      exact (hx t t').trans (ho.trans (hy t t').symm)
  · choose flags base hbase hform using (fun d : D ↦ d.property)
    let tag (d : D) : Fin 3 := if flags d then 1 else 0
    let σ : CodeRepresentation.Assignment I Y D := fun d ↦
      IntervalFiniteCoding.wrap (tag d) (fun _ ↦ r (base d))
    refine ⟨σ, ?_, fun _ ↦ True.intro⟩
    intro n x y hs t t'
    have htag (i : Fin n) : tag (x i) = tag (y i) :=
      IntervalFiniteCoding.wrap_symbol _ _ (hs.1 i)
    have hflags (i : Fin n) : flags (x i) = flags (y i) := by
      have ht := htag i
      cases hx : flags (x i) <;> cases hy : flags (y i)
      · rfl
      · have hv := congrArg Fin.val ht
        simp [tag, hx, hy] at hv
      · have hv := congrArg Fin.val ht
        simp [tag, hx, hy] at hv
      · rfl
    have hs' : CodeTupleSimilarFin
        (fun i ↦ IntervalFiniteCoding.wrap (tag (x i)) (fun _ ↦ r (base (x i))))
        (fun i ↦ IntervalFiniteCoding.wrap (tag (x i)) (fun _ ↦ r (base (y i)))) := by
      have he : (fun i ↦ σ (y i)) = (fun i ↦
          IntervalFiniteCoding.wrap (tag (x i)) (fun _ ↦ r (base (y i)))) := by
        funext i
        exact congrArg (fun s ↦ IntervalFiniteCoding.wrap s (fun _ ↦ r (base (y i))))
          (htag i).symm
      rw [he] at hs
      exact hs
    have hpos (s : Fin 3) : 0 < IntervalFiniteCoding.freshArity s := by
      unfold IntervalFiniteCoding.freshArity
      split <;> decide
    have hsim := IntervalFiniteCoding.similar_extract (fun i ↦ tag (x i))
      (fun i _ ↦ r (base (x i))) (fun i _ ↦ r (base (y i))) hs' id
      (fun i ↦ ⟨0, hpos _⟩)
    let f : Fin n → Bool := fun i ↦ flags (x i)
    have hyform (i : Fin n) : ((y i : BooleanInterval c) : C) =
        IntervalCodeTerms.form c (f i) (base (y i) : C) := by
      change ((y i : BooleanInterval c) : C) =
        IntervalCodeTerms.form c (flags (x i)) (base (y i) : C)
      rw [hflags]
      exact hform (y i)
    have eval (z : Fin n → D)
        (hz : ∀ i, ((z i : BooleanInterval c) : C) =
          IntervalCodeTerms.form c (f i) (base (z i) : C))
        (s : FiniteBooleanTerm n) :
        ((((s.eval z : D) : BooleanInterval c) : C) =
          IntervalCodeTerms.form c (IntervalCodeTerms.normal f s).1
            ((((IntervalCodeTerms.normal f s).2.eval (fun i ↦ base (z i)) : A) : C))) ∧
        ((((IntervalCodeTerms.normal f s).2.eval (fun i ↦ base (z i)) : A) : C) ≤ c) := by
      have he := IntervalCodeTerms.normal_eval c f (fun i ↦ (base (z i) : C))
        (fun i ↦ hbase (z i)) (fun i ↦ (z i : BooleanInterval c)) hz s
      simp only [← BooleanSubalgebra.subtype_apply, BooleanTerm.eval_hom]
      exact ⟨he.2, he.1⟩
    have hx (s s' : FiniteBooleanTerm n) : s.eval x = s'.eval x ↔
        (IntervalCodeTerms.normal f s).1 = (IntervalCodeTerms.normal f s').1 ∧
        (IntervalCodeTerms.normal f s).2.eval (fun i ↦ base (x i)) =
          (IntervalCodeTerms.normal f s').2.eval (fun i ↦ base (x i)) := by
      rw [← Subtype.val_inj, ← Subtype.val_inj,
        (eval x (fun i ↦ hform (x i)) s).1, (eval x (fun i ↦ hform (x i)) s').1]
      exact IntervalCodeTerms.form_eq_iff (A : Set C)
        (fun e he f hf ↦ A.sup_mem he hf) c hca _ _ _ _
        (eval x (fun i ↦ hform (x i)) s).2 (eval x (fun i ↦ hform (x i)) s').2
    have hy (s s' : FiniteBooleanTerm n) : s.eval y = s'.eval y ↔
        (IntervalCodeTerms.normal f s).1 = (IntervalCodeTerms.normal f s').1 ∧
        (IntervalCodeTerms.normal f s).2.eval (fun i ↦ base (y i)) =
          (IntervalCodeTerms.normal f s').2.eval (fun i ↦ base (y i)) := by
      rw [← Subtype.val_inj, ← Subtype.val_inj, (eval y hyform s).1, (eval y hyform s').1]
      exact IntervalCodeTerms.form_eq_iff (A : Set C)
        (fun e he f hf ↦ A.sup_mem he hf) c hca _ _ _ _
        (eval y hyform s).2 (eval y hyform s').2
    rw [hx, hy]
    exact and_congr_right fun _ ↦ ordinary _ _ hsim _ _

end Paper
