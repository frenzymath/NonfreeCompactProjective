import Paper.BooleanAlgebra.Presentation
import Mathlib.Tactic.DeriveCountable

/-!
# Countability of finite Boolean syntax

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the paragraph following
Definition 7.11, p. 50. Finite terms in countably many variable names form a
countable set. The syntax is the existing syntax of Definition 2.15.
-/

namespace Paper

/- Mathlib supplies the recursive constructor-tag encoding used below. -/
deriving instance Countable for BooleanTerm

/-- Finite Boolean terms over a countable symbol type are countable.

Source: the countability argument after Definition 7.11, p. 50.
Proof: encode each constructor by a natural-number tag, pairing its finitely
many arguments recursively; distinct constructors and arguments have distinct
encodings. Mathlib's `Countable` deriving handler constructs this injection.
-/
theorem booleanTerm_countable (S : Type*) [Countable S] : Countable (BooleanTerm S) :=
  inferInstance

end Paper
