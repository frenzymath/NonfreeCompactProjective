import Paper.Tree.QuantifierFreeType

/-!
# Atomic tests compute quantifier-free types

This module formalizes Proposition 3.7 of `literature/nonfree_tree_algebra_lecture.pdf`,
page 14.  The support of a formula records the free names occurring in its terms; in the
tree language, unary restrictions cannot add a second name and every relation has arity at
most two.
-/

namespace FirstOrder.Language

universe u v w u' v'

/-- The free names from the left side of a variable sum occurring in a term. -/
def Term.freeNameSupport {L : Language.{u, v}} {α : Type u'} {β : Type v'} :
    L.Term (α ⊕ β) → Set α
  | .var (Sum.inl a) => {a}
  | .var (Sum.inr _) => ∅
  | .func _ ts => ⋃ i, (ts i).freeNameSupport

/-- The free names occurring in a bounded formula. Bound variables are ignored. -/
def BoundedFormula.freeNameSupport {L : Language.{u, v}} {α : Type u'} {n : ℕ} :
    L.BoundedFormula α n → Set α
  | .falsum => ∅
  | .equal t₁ t₂ => t₁.freeNameSupport ∪ t₂.freeNameSupport
  | .rel _ ts => ⋃ i, (ts i).freeNameSupport
  | .imp φ ψ => φ.freeNameSupport ∪ ψ.freeNameSupport
  | .all φ => φ.freeNameSupport

end FirstOrder.Language

namespace Paper

universe u v w

namespace Tree

/-! The statement of Proposition 3.7. -/

/--
Proposition 3.7 (Computing a type from its atomic tests), page 14 of
`literature/nonfree_tree_algebra_lecture.pdf`.

For tuples `v` and `v'` and a named-parameter set `P`, equality of their quantifier-free
truth records is equivalent to agreement on every atomic formula in the disjoint name set
`ι ⊕ P`.  An atomic formula is represented here by a quantifier-free formula together with
its `IsAtomic` proof, and the two assignments are `Sum.elim v Subtype.val` and
`Sum.elim v' Subtype.val`.

Proof (the paper's proof).  A term starts from one tuple name, one parameter name, or the
root and then applies a finite sequence of restrictions.  Every restriction is unary, so
induction on this sequence shows that a term depends on at most one name.  A level
predicate has one term argument and each other predicate, including equality, has two;
therefore an atomic test depends on at most two names.  If all atomic answers agree,
structural induction on a quantifier-free formula gives agreement for negation,
conjunction and disjunction, hence for every formula in the truth records.  Conversely,
each atomic test is itself a quantifier-free formula, so equality of the records gives its
truth-value agreement.
-/
theorem qftpOver_eq_iff_atomic
    {L : Set (Ordinal.{u})} {I : Tree L} {ι : Type v} (P : Set I.Node)
    (v v' : ι → I.Node) :
    Tree.qftpOver v P = Tree.qftpOver v' P ↔
      ∀ (φ : Tree.QFFormula ι P), φ.val.IsAtomic →
        (φ.val.Realize (Sum.elim v Subtype.val) ↔
          φ.val.Realize (Sum.elim v' Subtype.val)) := by
  let a : (ι ⊕ P) → I.Node := Sum.elim v Subtype.val
  let a' : (ι ⊕ P) → I.Node := Sum.elim v' Subtype.val
  constructor
  · intro h φ hφ
    have hm := Set.ext_iff.mp h φ
    simpa [Tree.qftpOver, Tree.qftpWith, a, a'] using hm
  · intro h
    apply Set.ext
    intro φ
    change φ.val.Realize a ↔ φ.val.Realize a'
    have aux : ∀ {ψ : Tree.language.Formula (ι ⊕ P)}, ψ.IsQF →
        (ψ.Realize a ↔ ψ.Realize a') := by
      intro ψ hψ
      induction hψ with
      | falsum => exact Iff.rfl
      | of_isAtomic hA =>
          exact h ⟨_, hA.isQF⟩ hA
      | imp h₁ h₂ ih₁ ih₂ =>
          rw [FirstOrder.Language.Formula.realize_imp]
          exact imp_congr ih₁ ih₂
    exact aux φ.property

/--
Every atomic test in the tree language uses at most two names.  More precisely, its free
name support is the range of a map from `Fin n` for some `n ≤ 2`; repeated names are allowed
and the empty support is represented by `n = 0`.

Proof (the paper's proof, page 14).  Induct on terms.  A variable has one starting name,
the root has none, and applying a unary restriction leaves the support unchanged.  An
atomic equality has two term arguments, while every relation in the tree language is unary
or binary.  Taking the union of the supports of those arguments therefore gives a finite
set represented by at most two names.
-/
theorem atomicTest_usesAtMostTwo
    {ι : Type v} {π : Type w} (φ : Tree.QFFormula ι π) (hφ : φ.val.IsAtomic) :
    ∃ n : ℕ, n ≤ 2 ∧ ∃ names : Fin n → (ι ⊕ π),
      φ.val.freeNameSupport = Set.range names := by
  have term_support : ∀ (t : Tree.language.Term ((ι ⊕ π) ⊕ Fin 0)),
      t.freeNameSupport = ∅ ∨ ∃ name, t.freeNameSupport = {name} := by
    intro t
    induction t with
    | var x =>
        cases x with
        | inl a => exact Or.inr ⟨a, rfl⟩
        | inr b => exact Or.inl rfl
    | @func l f ts ih =>
        cases f with
        | root => simp [FirstOrder.Language.Term.freeNameSupport]
        | restrict i m =>
            simpa [FirstOrder.Language.Term.freeNameSupport, Fin.eq_zero,
              Set.iUnion_const] using ih 0
  have union_bound : ∀ (t₁ t₂ : Tree.language.Term ((ι ⊕ π) ⊕ Fin 0)),
      ∃ n : ℕ, n ≤ 2 ∧ ∃ names : Fin n → (ι ⊕ π),
        t₁.freeNameSupport ∪ t₂.freeNameSupport = Set.range names := by
    intro t₁ t₂
    rcases term_support t₁ with h₁ | ⟨a, h₁⟩ <;>
      rcases term_support t₂ with h₂ | ⟨b, h₂⟩
    · exact ⟨0, by decide, Fin.elim0, by simp [h₁, h₂]⟩
    · exact ⟨1, by decide, fun _ ↦ b, by simp [h₁, h₂]⟩
    · exact ⟨1, by decide, fun _ ↦ a, by simp [h₁, h₂]⟩
    · exact ⟨2, by decide, ![a, b], by simp [h₁, h₂]⟩
  have one_union : ∀ (ts : Fin 1 → Tree.language.Term ((ι ⊕ π) ⊕ Fin 0)),
      (⋃ j : Fin 1, (ts j).freeNameSupport) = (ts 0).freeNameSupport := by
    intro ts
    simp [Fin.eq_zero, Set.iUnion_const]
  have two_union : ∀ (ts : Fin 2 → Tree.language.Term ((ι ⊕ π) ⊕ Fin 0)),
      (⋃ j : Fin 2, (ts j).freeNameSupport) =
        (ts 0).freeNameSupport ∪ (ts 1).freeNameSupport := by
    intro ts
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
      induction j using Fin.cases with
      | zero => exact Or.inl hj
      | succ j => exact Or.inr (by simpa [Fin.eq_zero j] using hj)
    · intro hx
      rcases hx with hx | hx
      · exact Set.mem_iUnion.mpr ⟨0, hx⟩
      · exact Set.mem_iUnion.mpr ⟨1, hx⟩
  rcases φ with ⟨φ, _⟩
  cases hφ with
  | equal t₁ t₂ => exact union_bound t₁ t₂
  | rel R ts =>
      cases R <;>
        first
        | simpa only [FirstOrder.Language.Relations.boundedFormula,
            FirstOrder.Language.BoundedFormula.freeNameSupport, one_union,
            Set.union_self] using union_bound (ts 0) (ts 0)
        | simpa only [FirstOrder.Language.Relations.boundedFormula,
            FirstOrder.Language.BoundedFormula.freeNameSupport, two_union]
            using union_bound (ts 0) (ts 1)

end Tree

end Paper
