import Paper.Tree.QuantifierFreeType
import Paper.Tree.LanguageCountable
import Paper.SetTheory.Cardinals
import Mathlib.ModelTheory.Encoding

/-!
# A bound on parameter-free quantifier-free type records

Source: the syntax count in Lemma 4.15, pp. 30–31, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

/-- At most `theta` QF truth records use at most continuum many slot names and no
parameters. Source: the syntax count in Lemma 4.15, pp. 30–31.

Proof: the language has countably many symbols. Mathlib's finite-syntax encoding bounds
all formulas over the slots by the maximum of aleph zero and the sizes of the slot and
symbol types, hence by continuum. The QF formulas form a subtype, and their truth records
are subsets, giving at most `2 ^ continuum = theta` records. No consistency or realization
assumption is needed. -/
theorem qfType_card_le_theta (α : Type u) (hα : Cardinal.mk α ≤ Cardinal.continuum.{u}) :
    Cardinal.mk (Tree.QFType α Empty) ≤ Cardinals.theta.{u} := by
  let c : Cardinal.{u} := Cardinal.continuum
  let θ : Cardinal.{u} := Cardinals.theta
  have hc : Cardinal.aleph0 ≤ c := (Cardinal.cantor Cardinal.aleph0).le
  have hsym : Cardinal.mk Tree.language.Symbols ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hsym' : Cardinal.lift.{u, 0} (Cardinal.mk Tree.language.Symbols) ≤ c := by
    calc
      Cardinal.lift.{u, 0} (Cardinal.mk Tree.language.Symbols) ≤
          Cardinal.lift.{u, 0} Cardinal.aleph0 := Cardinal.lift_le.2 hsym
      _ = Cardinal.aleph0 := Cardinal.lift_aleph0
      _ ≤ c := hc
  have hsum : Cardinal.mk (α ⊕ Empty) +
      Cardinal.lift.{u, 0} (Cardinal.mk Tree.language.Symbols) ≤ c := by
    exact (add_le_add (by simpa [Cardinal.mk_sum] using hα) hsym').trans
      (by simp [c, Cardinal.add_eq_self hc])
  have hbase : Cardinal.mk (Tree.language.Formula (α ⊕ Empty)) ≤ c := by
    apply le_trans (Cardinal.mk_le_of_injective
      (f := fun φ : Tree.language.Formula (α ⊕ Empty) ↦
        (⟨0, φ⟩ : Σ n, Tree.language.BoundedFormula (α ⊕ Empty) n))
      (by intro a b h; exact eq_of_heq (Sigma.mk.inj h |>.2)))
    exact FirstOrder.Language.BoundedFormula.card_le.trans
      (max_le hc (by simpa [FirstOrder.Language.card] using hsum))
  have hqf : Cardinal.mk (Tree.QFFormula α Empty) ≤ c := (Cardinal.mk_subtype_le _).trans hbase
  change Cardinal.mk (Set (Tree.QFFormula α Empty)) ≤ θ
  rw [Cardinal.mk_set]
  have hp : (2 : Cardinal.{u}) ^ Cardinal.mk (Tree.QFFormula α Empty) ≤ 2 ^ c :=
    Cardinal.power_le_power_left (by simp) hqf
  simpa [θ, c, Cardinals.theta, Cardinals.c] using hp.trans_eq (by rfl)

end Paper.Tree
