import Paper.BooleanAlgebra.Interval
import Paper.BooleanAlgebra.FiniteTerms
import Paper.BooleanAlgebra.TermHomCompatibility
import Paper.BooleanAlgebra.DenseSubalgebra
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Normal forms for the shared finite Boolean-term syntax in a relative interval.
Source: the two-form construction in the proof of Lemma 7.17, pp. 54–55. -/

namespace Paper.IntervalCodeTerms

/-- An old element, or its complement relative to the interval unit. -/
def form {C : Type*} [GeneralizedBooleanAlgebra C] (c : C) (b : Bool) (a : C) : C :=
  if b then c \ a else a

/-- Meet of the two possible forms, recorded in the shared term syntax. -/
def meetNF {n : Nat} : Bool × FiniteBooleanTerm n → Bool × FiniteBooleanTerm n →
    Bool × FiniteBooleanTerm n
  | (false, a), (false, b) => (false, .inf a b)
  | (false, a), (true, b) => (false, .inf a (.compl b))
  | (true, a), (false, b) => (false, .inf b (.compl a))
  | (true, a), (true, b) => (true, .sup a b)

/-- Join of the two possible forms, recorded in the shared term syntax. -/
def joinNF {n : Nat} : Bool × FiniteBooleanTerm n → Bool × FiniteBooleanTerm n →
    Bool × FiniteBooleanTerm n
  | (false, a), (false, b) => (false, .sup a b)
  | (false, a), (true, b) => (true, .inf b (.compl a))
  | (true, a), (false, b) => (true, .inf a (.compl b))
  | (true, a), (true, b) => (true, .inf a b)

/-- Normalize an interval term to an old term and a relative-complement flag. -/
def normal {n : Nat} (flags : Fin n → Bool) : FiniteBooleanTerm n → Bool × FiniteBooleanTerm n
  | .symbol i => (flags i, .symbol i)
  | .bot => (false, .bot)
  | .top => (true, .bot)
  | .inf s t => meetNF (normal flags s) (normal flags t)
  | .sup s t => joinNF (normal flags s) (normal flags t)
  | .compl t => (!(normal flags t).1, (normal flags t).2)

/-- Normalization preserves evaluation and keeps the old coefficient below the bound. -/
theorem normal_eval {C : Type*} [BooleanAlgebra C] {n : Nat} (c : C)
    (flags : Fin n → Bool) (x : Fin n → C) (hx : ∀ i, x i ≤ c)
    (d : Fin n → BooleanInterval c)
    (hd : ∀ i, (d i : C) = form c (flags i) (x i)) (t : FiniteBooleanTerm n) :
    (normal flags t).2.eval x ≤ c ∧
      ((t.eval d : BooleanInterval c) : C) =
        form c (normal flags t).1 ((normal flags t).2.eval x) := by
  induction t with
  | symbol i => exact ⟨hx i, hd i⟩
  | bot => exact ⟨bot_le, rfl⟩
  | top => exact ⟨bot_le, by simp [normal, BooleanTerm.eval, form]⟩
  | inf s t hs ht =>
    rcases hsn : normal flags s with ⟨bs, a⟩
    rcases htn : normal flags t with ⟨bt, b⟩
    simp only [hsn, htn] at hs ht
    rcases hs with ⟨ha, hs⟩
    rcases ht with ⟨hb, ht⟩
    cases bs <;> cases bt <;>
      simp only [normal, hsn, htn, meetNF]
    · exact ⟨inf_le_left.trans ha, by
        simpa [normal, hsn, htn, meetNF, BooleanTerm.eval, form] using congrArg₂ Min.min hs ht⟩
    · refine ⟨inf_le_left.trans ha, ?_⟩
      change ((s.eval d : BooleanInterval c) : C) ⊓ ((t.eval d : BooleanInterval c) : C) = _
      rw [hs, ht]
      simp only [BooleanTerm.eval, form, Bool.false_eq_true,
        ↓reduceIte, sdiff_eq]
      rw [← inf_assoc, inf_eq_left.mpr ha]
    · refine ⟨inf_le_left.trans hb, ?_⟩
      change ((s.eval d : BooleanInterval c) : C) ⊓ ((t.eval d : BooleanInterval c) : C) = _
      rw [hs, ht]
      simp only [BooleanTerm.eval, form, Bool.false_eq_true,
        ↓reduceIte, sdiff_eq]
      rw [inf_comm, ← inf_assoc, inf_eq_left.mpr hb]
    · refine ⟨sup_le ha hb, ?_⟩
      change ((s.eval d : BooleanInterval c) : C) ⊓ ((t.eval d : BooleanInterval c) : C) = _
      rw [hs, ht]
      simpa [normal, hsn, htn, meetNF, BooleanTerm.eval, form] using
        (sdiff_sup (x := a.eval x) (y := c) (z := b.eval x)).symm
  | sup s t hs ht =>
    rcases hsn : normal flags s with ⟨bs, a⟩
    rcases htn : normal flags t with ⟨bt, b⟩
    simp only [hsn, htn] at hs ht
    rcases hs with ⟨ha, hs⟩
    rcases ht with ⟨hb, ht⟩
    cases bs <;> cases bt <;>
      simp only [normal, hsn, htn, joinNF]
    · exact ⟨sup_le ha hb, by
        simpa [normal, hsn, htn, joinNF, BooleanTerm.eval, form] using congrArg₂ Max.max hs ht⟩
    · refine ⟨inf_le_left.trans hb, ?_⟩
      change ((s.eval d : BooleanInterval c) : C) ⊔ ((t.eval d : BooleanInterval c) : C) = _
      rw [hs, ht]
      simpa [normal, hsn, htn, joinNF, BooleanTerm.eval, form, ← sdiff_eq, sup_comm] using
        (sdiff_sdiff_eq_sdiff_sup (x := c) (y := b.eval x) ha).symm
    · refine ⟨inf_le_left.trans ha, ?_⟩
      change ((s.eval d : BooleanInterval c) : C) ⊔ ((t.eval d : BooleanInterval c) : C) = _
      rw [hs, ht]
      simpa [normal, hsn, htn, joinNF, BooleanTerm.eval, form, ← sdiff_eq] using
        (sdiff_sdiff_eq_sdiff_sup (x := c) (y := a.eval x) hb).symm
    · refine ⟨inf_le_left.trans ha, ?_⟩
      change ((s.eval d : BooleanInterval c) : C) ⊔ ((t.eval d : BooleanInterval c) : C) = _
      rw [hs, ht]
      simpa [normal, hsn, htn, joinNF, BooleanTerm.eval, form] using
        (sdiff_inf (a := c) (b := a.eval x) (c := b.eval x)).symm
  | compl t ht =>
    rcases htn : normal flags t with ⟨b, a⟩
    simp only [htn] at ht
    simp only [normal, htn]
    refine ⟨ht.1, ?_⟩
    change c ⊓ ((t.eval d : BooleanInterval c) : C)ᶜ = _
    rw [ht.2]
    cases b
    · simp [form, sdiff_eq]
    · simpa [normal, htn, form, ← sdiff_eq] using sdiff_sdiff_eq_self ht.1

/-- In a join-closed set omitting the bound, relative forms have unique flags and coefficients. -/
theorem form_eq_iff {C : Type*} [GeneralizedBooleanAlgebra C] (U : Set C)
    (hU : ∀ e ∈ U, ∀ f ∈ U, e ⊔ f ∈ U)
    (c : C) (hc : c ∉ U) (b b' : Bool) (a a' : U)
    (ha : (a : C) ≤ c) (ha' : (a' : C) ≤ c) :
    form c b (a : C) = form c b' (a' : C) ↔ b = b' ∧ a = a' := by
  have hne (e f : U) (hf : (f : C) ≤ c) : (e : C) ≠ c \ (f : C) := by
    intro he
    apply hc
    have hcf : c = (f : C) ⊔ (e : C) := by
      rw [he]
      exact (sup_sdiff_cancel_right hf).symm
    rw [hcf]
    exact hU f f.property e e.property
  cases b <;> cases b'
  · exact ⟨fun h ↦ ⟨rfl, Subtype.ext h⟩, fun h ↦ congrArg Subtype.val h.2⟩
  · simp [form, hne a a' ha']
  · simp [form, Ne.symm (hne a' a ha)]
  · simp only [form, ↓reduceIte, true_and]
    constructor
    · intro h
      apply Subtype.ext
      have he := congrArg (fun z ↦ c \ z) h
      simpa only [sdiff_sdiff_eq_self ha, sdiff_sdiff_eq_self ha'] using he
    · rintro ⟨_, rfl⟩
      rfl

/-- Every evaluated term on old or relative-old inputs again has one of the two forms. -/
theorem exists_form_eval {C : Type*} [BooleanAlgebra C] (A : BooleanSubalgebra C)
    {n : Nat} (c : C) (flags : Fin n → Bool) (x : Fin n → A)
    (hx : ∀ i, (x i : C) ≤ c) (d : Fin n → BooleanInterval c)
    (hd : ∀ i, (d i : C) = form c (flags i) (x i : C)) (t : FiniteBooleanTerm n) :
    ∃ (b : Bool) (a : A), (a : C) ≤ c ∧
      ((t.eval d : BooleanInterval c) : C) = form c b (a : C) := by
  have h := normal_eval c flags (fun i ↦ (x i : C)) hx d hd t
  have hcoe : (((normal flags t).2.eval x : A) : C) =
      (normal flags t).2.eval (fun i ↦ (x i : C)) :=
    BooleanTerm.eval_hom A.subtype x (normal flags t).2
  refine ⟨(normal flags t).1, (normal flags t).2.eval x, ?_, ?_⟩
  · simpa only [hcoe] using h.1
  · simpa only [hcoe] using h.2

/-- The old elements below the bound, together with their relative complements. -/
def subalgebra {C : Type*} [BooleanAlgebra C] (A : BooleanSubalgebra C) (c : C) :
    BooleanSubalgebra (BooleanInterval c) where
  carrier := {d | ∃ (b : Bool) (a : A), (a : C) ≤ c ∧ (d : C) = form c b (a : C)}
  bot_mem' := ⟨false, ⊥, bot_le, rfl⟩
  compl_mem' := by
    rintro d ⟨b, a, ha, hd⟩
    refine ⟨!b, a, ha, ?_⟩
    change c ⊓ (d : C)ᶜ = _
    rw [hd]
    cases b
    · simp [form, sdiff_eq]
    · simpa [form, ← sdiff_eq] using sdiff_sdiff_eq_self ha
  supClosed' := by
    rintro d ⟨b, a, ha, hd⟩ e ⟨b', a', ha', he⟩
    exact exists_form_eval A c ![b, b'] ![a, a']
      (by intro i; fin_cases i <;> assumption) ![d, e]
      (by intro i; fin_cases i <;> assumption) (.sup (.symbol 0) (.symbol 1))
  infClosed' := by
    rintro d ⟨b, a, ha, hd⟩ e ⟨b', a', ha', he⟩
    exact exists_form_eval A c ![b, b'] ![a, a']
      (by intro i; fin_cases i <;> assumption) ![d, e]
      (by intro i; fin_cases i <;> assumption) (.inf (.symbol 0) (.symbol 1))

/-- Any interval subalgebra containing all old elements below the bound is dense. -/
theorem dense_of_contains {C : Type*} [BooleanAlgebra C] (A : BooleanSubalgebra C)
    (hA : IsDenseSubalgebra A) (c : C) (D : BooleanSubalgebra (BooleanInterval c))
    (hD : ∀ a ∈ A, ∀ ha : a ≤ c, (⟨a, ha⟩ : BooleanInterval c) ∈ D) :
    IsDenseSubalgebra D := by
  intro x hx
  have hxc : (⊥ : C) < (x : C) := hx
  obtain ⟨a, ha, hapos, hax⟩ := hA (x : C) hxc
  refine ⟨⟨a, hax.trans x.property⟩, hD a ha _, hapos, hax⟩

/-- With an old bound, membership in the two-form algebra is exactly old membership. -/
theorem mem_subalgebra_iff_of_mem {C : Type*} [BooleanAlgebra C]
    (A : BooleanSubalgebra C) (c : C) (hc : c ∈ A) (d : BooleanInterval c) :
    d ∈ subalgebra A c ↔ (d : C) ∈ A := by
  constructor
  · rintro ⟨b, a, _, hd⟩
    rw [hd]
    cases b
    · exact a.property
    · exact A.sdiff_mem hc a.property
  · intro hd
    exact ⟨false, ⟨d, hd⟩, d.property, rfl⟩

/-- Translate relative operations using an additional first variable for the unit. -/
def relative {n : Nat} : FiniteBooleanTerm n → FiniteBooleanTerm (n + 1)
  | .symbol i => .symbol i.succ
  | .bot => .bot
  | .top => .symbol 0
  | .inf s t => .inf (relative s) (relative t)
  | .sup s t => .sup (relative s) (relative t)
  | .compl t => .inf (.symbol 0) (.compl (relative t))

/-- Translation evaluates to the ambient value of the relative term. -/
theorem relative_eval {C : Type*} [BooleanAlgebra C] {n : Nat} (c : C)
    (d : Fin n → BooleanInterval c) (t : FiniteBooleanTerm n) :
    ((t.eval d : BooleanInterval c) : C) =
      (relative t).eval (Fin.cons c (fun i ↦ (d i : C))) := by
  induction t <;> simp_all [relative, BooleanTerm.eval]

end Paper.IntervalCodeTerms
