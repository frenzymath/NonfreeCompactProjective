import Paper.Tree.Language
import Mathlib.Data.Nat.Pairing

/-!
# Countability of the tree language

Source: Definition 3.5, pp. 12–13, and Lemma 4.15, pp. 30–31, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

/-- The tree language has countably many symbols. Source: Definition 3.5 and Lemma 4.15.

Proof: code root and restriction symbols by a constructor tag and their natural-number
indices. Code each relation in the same way. The finitely many choice indices are natural
numbers below three. Both codes are injective, and the symbol type is their disjoint sum. -/
instance language_symbols_countable : Countable language.Symbols := by
  let fcode : (Σ n, FunctionSymbol n) → ℕ
    | ⟨_, .root⟩ => Nat.pair 0 0
    | ⟨_, .restrict i m⟩ => Nat.pair 1 (Nat.pair i m.val)
  let rcode : (Σ n, RelationSymbol n) → ℕ
    | ⟨_, .finiteLevel n⟩ => Nat.pair 0 n
    | ⟨_, .omegaLevel⟩ => Nat.pair 1 0
    | ⟨_, .initialSegment⟩ => Nat.pair 2 0
    | ⟨_, .equalPrefix n⟩ => Nat.pair 3 n
    | ⟨_, .siblingLess⟩ => Nat.pair 4 0
    | ⟨_, .successor n m⟩ => Nat.pair 5 (Nat.pair n m.val)
  have hf : Function.Injective fcode := by
    intro x y h
    rcases x with ⟨n, f⟩
    rcases y with ⟨m, g⟩
    cases f <;> cases g <;> simp_all [fcode]
    all_goals apply Fin.ext; exact h.2
  have hr : Function.Injective rcode := by
    intro x y h
    rcases x with ⟨n, f⟩
    rcases y with ⟨m, g⟩
    cases f <;> cases g <;> simp_all [rcode]
    all_goals apply Fin.ext; exact h.2
  let : Countable (Σ n, FunctionSymbol n) := hf.countable
  let : Countable (Σ n, RelationSymbol n) := hr.countable
  unfold language FirstOrder.Language.Symbols
  infer_instance

end Paper.Tree
