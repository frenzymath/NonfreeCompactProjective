import Paper.Codes.StageMarkerOrder
import Paper.Codes.ApplicationSimilarity

/-!
# Selecting old inputs, pieces and nodes from insertion codes

Source: Definition 7.11, pp. 49–50, and the two entry comparisons in the
proof of Proposition 7.14, p. 52, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v

set_option backward.isDefEq.respectTransparency false

/-- The symbol at the outside of a finite shape, if it has one.
Source: Definition 3.19, p. 18. This forgets only the child shapes and arity proof. -/
def FiniteCodeShape.outerSymbol {A : CodeAlphabet.{v}} : FiniteCodeShape A → Option A.Symbol
  | .slot => none
  | .app symbol _ => some symbol.val

/-- Equal insertion-code shapes have exactly the same recorded insertion symbol.
Source: Definition 7.11 and Proposition 7.14, pp. 49 and 52. Apply the outer
symbol projection to the shape equality. In particular the two old/new counts,
Boolean terms, and ordered piece/copy lists are recorded without stage labels. -/
theorem stageCodeInsertion_symbol_eq_of_shape_eq {A : CodeAlphabet.{v}} {J : Type u}
    {r s r' s' : ℕ} (term : BooleanTerm (Fin r ⊕ Fin s))
    (term' : BooleanTerm (Fin r' ⊕ Fin s'))
    (pairs : Fin s → ℕ × ℕ) (pairs' : Fin s' → ℕ × ℕ)
    (marker marker' : J)
    (old : Fin r → FiniteCode (stageCodeAlphabet A) J)
    (old' : Fin r' → FiniteCode (stageCodeAlphabet A) J)
    (pieces : Fin (stageCodePieces pairs).length → FiniteCode (stageCodeAlphabet A) J)
    (pieces' : Fin (stageCodePieces pairs').length → FiniteCode (stageCodeAlphabet A) J)
    (nodes : Fin s → J) (nodes' : Fin s' → J)
    (h : (stageCodeInsertion term pairs marker old pieces nodes).shape =
      (stageCodeInsertion term' pairs' marker' old' pieces' nodes').shape) :
    StageCodeSymbol.insertion (A := A) r s term pairs = .insertion r' s' term' pairs' := by
  exact Option.some.inj (congrArg FiniteCodeShape.outerSymbol h)

/-- Corresponding old-input and piece subcodes have similar joint codes.

Source: Proposition 7.14, old-entry comparison, p. 52. Apply finite application
selection at the old or piece argument index. Retaining a common parent/child
selection preserves all relations between the selected entries and all repetitions.
Each parent may have its own term, arity, and piece/copy list; empty blocks are allowed. -/
theorem stageCodeInsertion_old_piece_similar
    {L : Set (Ordinal.{u})} {I : Tree L} {A : CodeAlphabet.{v}} {n m : ℕ}
    (r s : Fin n → ℕ) (term : ∀ i, BooleanTerm (Fin (r i) ⊕ Fin (s i)))
    (pairs : ∀ i, Fin (s i) → ℕ × ℕ) (marker marker' : Fin n → I.Node)
    (old old' : ∀ i, Fin (r i) → FiniteCode (stageCodeAlphabet A) I.Node)
    (pieces pieces' : ∀ i, Fin (stageCodePieces (pairs i)).length →
      FiniteCode (stageCodeAlphabet A) I.Node)
    (nodes nodes' : ∀ i, Fin (s i) → I.Node)
    (h : CodeTupleSimilarFin
      (fun i ↦ Code.finite (stageCodeInsertion (term i) (pairs i)
        (marker i) (old i) (pieces i) (nodes i)))
      (fun i ↦ Code.finite (stageCodeInsertion (term i) (pairs i)
        (marker' i) (old' i) (pieces' i) (nodes' i))))
    (parent : Fin m → Fin n)
    (child : ∀ i, Fin (r (parent i)) ⊕ Fin (stageCodePieces (pairs (parent i))).length) :
    CodeTupleSimilarFin
      (fun i ↦ Code.finite (Sum.elim (old (parent i)) (pieces (parent i)) (child i)))
      (fun i ↦ Code.finite (Sum.elim (old' (parent i)) (pieces' (parent i)) (child i))) := by
  let index (i : Fin m) :
      Fin ((stageCodeAlphabet A).arity (.insertion (r (parent i)) (s (parent i))
        (term (parent i)) (pairs (parent i)))) :=
    Sum.elim
      (fun j ↦ Fin.natAdd 1 (Fin.castAdd
        ((stageCodePieces (pairs (parent i))).length + s (parent i)) j))
      (fun j ↦ Fin.natAdd 1 (Fin.natAdd (r (parent i)) (Fin.castAdd (s (parent i)) j)))
      (child i)
  have hc := CodeTupleSimilarFin.application_children (A := stageCodeAlphabet A) (n := n)
    (fun i ↦ StageCodeSymbol.insertion (A := A) (r i) (s i) (term i) (pairs i))
    _ _ h parent index
  have select (a : ∀ i, Fin (r i) → FiniteCode (stageCodeAlphabet A) I.Node)
      (p : ∀ i, Fin (stageCodePieces (pairs i)).length →
        FiniteCode (stageCodeAlphabet A) I.Node)
      (z : Fin n → I.Node) (v : ∀ i, Fin (s i) → I.Node) (i : Fin m) :
      (Fin.append (fun _ : Fin 1 ↦ FiniteCode.node (z (parent i)))
        (Fin.append (a (parent i))
          (Fin.append (p (parent i)) (fun j ↦ FiniteCode.node (v (parent i) j)))))
        (index i) = Sum.elim (a (parent i)) (p (parent i)) (child i) := by
    cases hc : child i with
    | inl j => simp [index, hc]
    | inr j => simp [index, hc]
  simpa only [select] using hc

/-- Corresponding generator slots have equal joint node types.

Source: Proposition 7.14, copied-factor comparison, p. 52. Select the node
argument as a child code, then select its empty path. These are common address
selections from the original joint tuple, so cross-entry relations and repeated
occurrences are retained. No injectivity of the node maps is assumed. -/
theorem stageCodeInsertion_nodes_qftp
    {L : Set (Ordinal.{u})} {I : Tree L} {A : CodeAlphabet.{v}} {n m : ℕ}
    (r s : Fin n → ℕ) (term : ∀ i, BooleanTerm (Fin (r i) ⊕ Fin (s i)))
    (pairs : ∀ i, Fin (s i) → ℕ × ℕ) (marker marker' : Fin n → I.Node)
    (old old' : ∀ i, Fin (r i) → FiniteCode (stageCodeAlphabet A) I.Node)
    (pieces pieces' : ∀ i, Fin (stageCodePieces (pairs i)).length →
      FiniteCode (stageCodeAlphabet A) I.Node)
    (nodes nodes' : ∀ i, Fin (s i) → I.Node)
    (h : CodeTupleSimilarFin
      (fun i ↦ Code.finite (stageCodeInsertion (term i) (pairs i)
        (marker i) (old i) (pieces i) (nodes i)))
      (fun i ↦ Code.finite (stageCodeInsertion (term i) (pairs i)
        (marker' i) (old' i) (pieces' i) (nodes' i))))
    (parent : Fin m → Fin n) (child : ∀ i, Fin (s (parent i))) :
    Tree.qftp (fun i ↦ nodes (parent i) (child i)) =
      Tree.qftp (fun i ↦ nodes' (parent i) (child i)) := by
  let index (i : Fin m) :
      Fin ((stageCodeAlphabet A).arity (.insertion (r (parent i)) (s (parent i))
        (term (parent i)) (pairs (parent i)))) :=
    Fin.natAdd 1 (Fin.natAdd (r (parent i))
      (Fin.natAdd (stageCodePieces (pairs (parent i))).length (child i)))
  have hc := CodeTupleSimilarFin.application_children (A := stageCodeAlphabet A) (n := n)
    (fun i ↦ StageCodeSymbol.insertion (A := A) (r i) (s i) (term i) (pairs i))
    _ _ h parent index
  simp only [index, Fin.append_right] at hc
  have hp := hc.qftp_selected_parameters (fun i : Fin m ↦ (i, (0, false, [])))
  exact hp

end Paper
