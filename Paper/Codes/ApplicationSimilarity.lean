import Paper.Codes.Similarity
import Paper.Tree.TypeRestriction

/-!
# Selecting finite application subcodes in a joint comparison

Source: Definitions 3.19–3.20, p. 18, Lemma 3.8, p. 14, and the old-input
selection in Proposition 7.14, p. 52, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Prefixing a finite application address selects the indicated child code.
Source: Definitions 3.19–3.20, p. 18. Evaluate the finite path recursively.
Invalid addresses remain invalid, and hence still denote the common root. -/
theorem FiniteCode.app_parameterAt {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} (symbol : A.Symbol)
    (inputs : Fin (A.arity symbol) → FiniteCode A I.Node)
    (i : Fin (A.arity symbol)) (address : CodeShape.Address) :
    (Code.finite (.app symbol inputs)).parameterAt
      (address.1, address.2.1, i.val :: address.2.2) =
        (Code.finite (inputs i)).parameterAt address := by
  rcases address with ⟨n, b, path⟩
  cases b with
  | true => rfl
  | false =>
      by_cases hn : n = 0
      · subst n
        simp only [Code.parameterAt, Code.shape, Code.parameterList, CodeShape.parameterAt,
          FiniteCode.app, FiniteCode.shape, FiniteCode.parameterList,
          FiniteCodeShape.parameterAt, dite_eq_left i.isLt, ↓reduceDIte]
        rfl
      · simp only [Code.parameterAt, Code.shape, Code.parameterList,
          CodeShape.parameterAt, dite_eq_right hn]

/-- Corresponding selected children of similar finite applications are similar.

Source: the old-input and piece-code selection in Proposition 7.14, p. 52.
Constructor injectivity recovers child shapes. Prefix each selected child's
address by its parent argument position and restrict the original joint type
along this common selection. The selection may repeat parents, children, and
addresses; parents may have different arities and both tuple sizes may be zero. -/
theorem CodeTupleSimilarFin.application_children
    {L : Set (Ordinal.{u})} {I : Tree L} {A : CodeAlphabet.{v}} {n m : ℕ}
    (symbols : Fin n → A.Symbol)
    (a b : ∀ i, Fin (A.arity (symbols i)) → FiniteCode A I.Node)
    (h : CodeTupleSimilarFin
      (fun i ↦ Code.finite (.app (symbols i) (a i)))
      (fun i ↦ Code.finite (.app (symbols i) (b i))))
    (parent : Fin m → Fin n) (child : ∀ i, Fin (A.arity (symbols (parent i)))) :
    CodeTupleSimilarFin
      (fun i ↦ Code.finite (a (parent i) (child i)))
      (fun i ↦ Code.finite (b (parent i) (child i))) := by
  constructor
  · intro i
    have hs := h.1 (parent i)
    simp only [Code.shape, FiniteCode.app, FiniteCode.shape, CodeShape.finite.injEq,
      FiniteCodeShape.app.injEq, heq_eq_eq, true_and] at hs
    exact congrArg CodeShape.finite (congrFun hs (child i))
  · let select : Fin m × CodeShape.Address → Fin n × CodeShape.Address :=
      fun p ↦ (parent p.1, p.2.1, p.2.2.1, (child p.1).val :: p.2.2.2)
    have ha : Code.jointParameterValues
        (fun i ↦ Code.finite (a (parent i) (child i))) =
        Code.jointParameterValues
          (fun i ↦ Code.finite (.app (symbols i) (a i))) ∘ select := by
      funext p
      exact (FiniteCode.app_parameterAt (symbols (parent p.1))
        (a (parent p.1)) (child p.1) p.2).symm
    have hb : Code.jointParameterValues
        (fun i ↦ Code.finite (b (parent i) (child i))) =
        Code.jointParameterValues
          (fun i ↦ Code.finite (.app (symbols i) (b i))) ∘ select := by
      funext p
      exact (FiniteCode.app_parameterAt (symbols (parent p.1))
        (b (parent p.1)) (child p.1) p.2).symm
    rw [ha, hb]
    exact (Tree.qftp_restrictions I).2 I Empty.elim Empty.elim _ _ select h.2

end Paper
