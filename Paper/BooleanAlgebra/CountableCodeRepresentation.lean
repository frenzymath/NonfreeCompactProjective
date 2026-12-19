import Paper.BooleanAlgebra.CodeRepresentation

/-!
# Constant codes for a countable Boolean algebra

Source: Proposition 7.21, first construction paragraph, printed p. 56 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.CodeRepresentation

universe u v

/-- A countable Boolean algebra has finite ordinary codes over any parameter tree.

Source: the paragraph "Stop just before the omitted factor" in the proof of
Proposition 7.21, printed p. 56 of `literature/nonfree_tree_algebra_lecture.pdf`.

Proof: take the elements themselves as the countable alphabet and give every
symbol arity zero. Code an element by its own nullary application. Equality of
code shapes recovers the outer symbol, hence the element. Thus similar tuples
are equal, so all Boolean equations agree. Every code is finite and no tree
parameter is used. Empty tuples, finite algebras, and the trivial algebra are
included.
-/
theorem exists_finite_ordinary_of_countable
    {L : Set (Ordinal.{u})} (I : Tree L)
    (B : Type v) [BooleanAlgebra B] [Countable B] :
    ∃ (A : CodeAlphabet.{v}) (c : Assignment I A B),
      IsOrdinary c ∧ ∀ b, (c b).IsFinite := by
  let A : CodeAlphabet.{v} :=
    { Symbol := B
      countable_symbol := inferInstance
      arity := fun _ ↦ 0 }
  let c : Assignment I A B :=
    fun b ↦ Code.finite (FiniteCode.app b Fin.elim0)
  refine ⟨A, c, ?_, fun _ ↦ trivial⟩
  intro n x y hsimilar t t'
  have hxy : x = y := by
    funext i
    let symbol : CodeShape A → Option B
      | .finite (.app s _) => some s.val
      | _ => none
    have hi := congrArg symbol (hsimilar.1 i)
    change some (x i) = some (y i) at hi
    exact Option.some.inj hi
  subst y
  rfl

end Paper.CodeRepresentation
