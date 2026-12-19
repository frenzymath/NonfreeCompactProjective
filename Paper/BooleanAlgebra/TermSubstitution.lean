import Paper.BooleanAlgebra.TermSyntax
import Mathlib.Data.Finset.Lattice.Fold

/-! # Substitution and finite folds of Boolean syntax

Source: Definition 2.15, p. 8, and the common substitution in the proof of
Proposition 7.14, p. 52, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.BooleanTerm

universe u v w

/-- Substitute Boolean terms for symbols, as in Proposition 7.14, p. 52. -/
def substitute {S : Type u} {T : Type v} (f : S → BooleanTerm T) :
    BooleanTerm S → BooleanTerm T
  | .symbol s => f s
  | .bot => .bot
  | .top => .top
  | .compl t => .compl (t.substitute f)
  | .inf t r => .inf (t.substitute f) (r.substitute f)
  | .sup t r => .sup (t.substitute f) (r.substitute f)

/-- Evaluation commutes with substitution.
Source: Definition 2.15, p. 8. Induct on the six syntax constructors. -/
theorem eval_substitute {S : Type u} {T : Type v} {B : Type w} [BooleanAlgebra B]
    (f : S → BooleanTerm T) (t : BooleanTerm S) (b : T → B) :
    (t.substitute f).eval b = t.eval (fun s ↦ (f s).eval b) := by
  induction t <;> simp_all [substitute, eval]

/-- The ordered conjunction of a list, including the empty conjunction.
Source: Definition 2.15 and the finite entries in Lemma 7.13, pp. 8 and 51. -/
def infList {S : Type u} : List (BooleanTerm S) → BooleanTerm S
  | [] => .top
  | t :: ts => .inf t (infList ts)

/-- The ordered disjunction of a list, including the empty disjunction.
Source: Definition 2.15 and the used pieces in Lemma 7.13, pp. 8 and 51. -/
def supList {S : Type u} : List (BooleanTerm S) → BooleanTerm S
  | [] => .bot
  | t :: ts => .sup t (supList ts)

/-- A syntactic finite meet evaluates to the corresponding finite meet.
Source: Lemma 7.13, p. 51. Induct on the enumerating list, then discard
repetitions using idempotence of meet. -/
theorem eval_infList {S : Type u} {B : Type v} [BooleanAlgebra B]
    (ts : List (BooleanTerm S)) (b : S → B) :
    (infList ts).eval b = ts.foldr (fun t z ↦ t.eval b ⊓ z) ⊤ := by
  induction ts <;> simp_all [infList, eval]

/-- A syntactic finite join evaluates to the corresponding finite join.
Source: Lemma 7.13, p. 51. Induct on the enumerating list. -/
theorem eval_supList {S : Type u} {B : Type v} [BooleanAlgebra B]
    (ts : List (BooleanTerm S)) (b : S → B) :
    (supList ts).eval b = ts.foldr (fun t z ↦ t.eval b ⊔ z) ⊥ := by
  induction ts <;> simp_all [supList, eval]

/-- The syntactic meet over any finite set has the expected evaluation.
Source: Lemma 7.13, p. 51. Commute evaluation with the list fold and use
the equality of an idempotent list meet and its finite-set meet. -/
theorem eval_infList_finset {S : Type u} {B : Type v} [BooleanAlgebra B]
    {ι : Type w} (slots : Finset ι) (f : ι → BooleanTerm S) (b : S → B) :
    (infList (slots.toList.map f)).eval b = slots.inf (fun i ↦ (f i).eval b) := by
  classical
  rw [eval_infList, ← List.foldr_map, ← List.foldr_map,
    List.foldr_inf_eq_inf_toFinset]
  simp only [List.map_map]
  have hset (g : ι → B) : (slots.toList.map g).toFinset = slots.image g := by
    ext x
    simp
  rw [hset, Finset.inf_image]
  rfl

/-- The syntactic join over any finite set has the expected evaluation.
Source: Lemma 7.13, p. 51. The dual of finite-meet evaluation. -/
theorem eval_supList_finset {S : Type u} {B : Type v} [BooleanAlgebra B]
    {ι : Type w} (slots : Finset ι) (f : ι → BooleanTerm S) (b : S → B) :
    (supList (slots.toList.map f)).eval b = slots.sup (fun i ↦ (f i).eval b) := by
  classical
  rw [eval_supList, ← List.foldr_map, ← List.foldr_map,
    List.foldr_sup_eq_sup_toFinset]
  simp only [List.map_map]
  have hset (g : ι → B) : (slots.toList.map g).toFinset = slots.image g := by
    ext x
    simp
  rw [hset, Finset.sup_image]
  rfl

end Paper.BooleanTerm
