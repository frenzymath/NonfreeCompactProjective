import Paper.Codes.Shape
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The continuum bound for code shapes

Source: the shape-count paragraph after Definition 3.20, p. 19, and the
proof of Lemma 4.20, p. 34, of `literature/nonfree_tree_algebra_lecture.pdf`.
Finite shapes inject into the countable type of terms with one variable.
Countable shapes are sequences of pairs of finite shapes, so there are at
most `aleph0 ^ aleph0 = continuum` shapes.
-/

namespace Paper.ShapePaddingCardinality
universe u

/-- A shape as a term whose every variable is the unique element of `Unit`. -/
def shapeAsTerm (A : CodeAlphabet.{u}) : FiniteCodeShape A → FiniteCode A Unit
  | .slot => .var Unit.unit
  | .app s inputs => .func s (fun i => shapeAsTerm A (inputs i))
/-- Erasing the distinction between a slot and a unit variable loses no shape data. -/
lemma shapeAsTerm_injective (A : CodeAlphabet.{u}) :
    Function.Injective (shapeAsTerm A) := by
  intro x
  induction x with
  | slot =>
      intro y h
      cases y with
      | slot => rfl
      | app s inputs => cases h
  | app s inputs ih =>
      intro y h
      cases y with
      | slot => cases h
      | app t ys =>
          injection h with l_eq f_eq ts_eq
          cases l_eq
          have hst : s = t := eq_of_heq f_eq
          cases hst
          have hts : (fun i => shapeAsTerm A (inputs i)) =
              (fun i => shapeAsTerm A (ys i)) := eq_of_heq ts_eq
          congr
          funext i
          exact ih i (congrFun hts i)

/-- There are at most countably many finite shapes over a countable alphabet. -/
lemma finite_shape_count (A : CodeAlphabet.{u}) :
    Cardinal.mk (FiniteCodeShape A) ≤ Cardinal.aleph0 := by
  exact Cardinal.mk_le_aleph0_iff.mpr (Function.Injective.countable (shapeAsTerm_injective A))

/-- Pairs of finite shapes are countable. -/
lemma shape_pair_count (A : CodeAlphabet.{u}) :
    Cardinal.mk (FiniteCodeShape A × FiniteCodeShape A) ≤ Cardinal.aleph0 := by
  let : Countable (FiniteCodeShape A) :=
    Function.Injective.countable (shapeAsTerm_injective A)
  exact Cardinal.mk_le_aleph0_iff.mpr inferInstance

/-- Sequences of pairs of finite shapes have cardinality at most the continuum. -/
lemma shape_fun_count (A : CodeAlphabet.{u}) :
    Cardinal.mk (Nat → FiniteCodeShape A × FiniteCodeShape A) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_arrow]
  have hbase : Cardinal.lift.{0, u} (Cardinal.mk
      (FiniteCodeShape A × FiniteCodeShape A)) ≤ Cardinal.aleph0 := by
    simpa using shape_pair_count A
  have hexp : Cardinal.lift.{u, 0} (Cardinal.mk Nat) = Cardinal.aleph0 := by
    simp
  rw [hexp]
  exact (Cardinal.power_le_power_right hbase).trans_eq Cardinal.aleph0_power_aleph0

/-- Finite and countable code shapes together have cardinality at most the continuum. -/
lemma shape_count (A : CodeAlphabet.{u}) :
    Cardinal.mk (CodeShape A) ≤ Cardinal.continuum := by
  let shapeSum : CodeShape A → FiniteCodeShape A ⊕ CountableCodeShape A :=
    fun σ => match σ with
      | .finite s => Sum.inl s
      | .countable s => Sum.inr s
  have hshapeSum : Function.Injective shapeSum := by
    intro x y h
    cases x <;> cases y <;> simp [shapeSum] at h ⊢
    · exact h
    · exact h
  have hcountable :
      Cardinal.mk (CountableCodeShape A) ≤
        Cardinal.mk (Nat → FiniteCodeShape A × FiniteCodeShape A) := by
    exact Cardinal.mk_le_of_injective (f := fun s : CountableCodeShape A => s.pairs) (by
      intro s t h
      cases s
      cases t
      cases h
      rfl)
  calc
    Cardinal.mk (CodeShape A) ≤
        Cardinal.mk (FiniteCodeShape A ⊕ CountableCodeShape A) :=
      Cardinal.mk_le_of_injective hshapeSum
    _ = Cardinal.mk (FiniteCodeShape A) + Cardinal.mk (CountableCodeShape A) := by
      rw [Cardinal.mk_sum]
      simp
    _ ≤ Cardinal.mk (FiniteCodeShape A) +
        Cardinal.mk (Nat → FiniteCodeShape A × FiniteCodeShape A) :=
      add_le_add_right hcountable _
    _ ≤ Cardinal.aleph0 + Cardinal.mk (Nat → FiniteCodeShape A × FiniteCodeShape A) :=
      add_le_add_left (finite_shape_count A) _
    _ ≤ Cardinal.aleph0 + Cardinal.continuum := add_le_add_right (shape_fun_count A) _
    _ = Cardinal.continuum := Cardinal.aleph0_add_continuum

end Paper.ShapePaddingCardinality
