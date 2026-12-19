import Paper.Codes.Similarity
import Paper.Tree.TypeRestriction

/-! # Similarity of corresponding finite components

Source: the subcode selection in the proof of Lemma 7.15, p. 53 of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

universe u v

namespace Paper

private def badPath {A : CodeAlphabet.{u}} : FiniteCodeShape A → List Nat
  | .slot => [0]
  | .app (n := n) _ _ => [n]

private def rootAddress {A : CodeAlphabet.{u}} : CodeShape A → CodeShape.Address
  | .finite _ => (1, false, [])
  | .countable s => (0, false, badPath (s.pairs 0).1)

private theorem badPath_none {A : CodeAlphabet.{u}} {J : Type v}
    (shape : FiniteCodeShape A) (params : FiniteCodeShape.ParameterList shape J) :
    FiniteCodeShape.parameterAt shape params (badPath shape) = none := by
  cases shape with
  | slot => rfl
  | app s inputs => simp [badPath, FiniteCodeShape.parameterAt]

private theorem rootAddress_none {A : CodeAlphabet.{u}} {J : Type v}
    (shape : CodeShape A) (params : CodeShape.ParameterList shape J) :
    CodeShape.parameterAt shape params (rootAddress shape) = none := by
  cases shape with
  | finite s => rfl
  | countable s =>
    exact badPath_none (s.pairs 0).1 ((params 0).1)

private theorem code_rootAddress {A : CodeAlphabet.{u}} {L : Set (Ordinal.{v})} {I : Tree L}
    (code : Code A I.Node) : code.parameterAt (rootAddress code.shape) = I.root := by
  unfold Code.parameterAt
  rw [rootAddress_none]

private def subshape {A : CodeAlphabet.{u}} (shape : CodeShape A) (side : Bool) (k : Nat) : CodeShape A :=
  match shape with
  | .finite s => .finite s
  | .countable s => .finite (if side then (s.pairs k).2 else (s.pairs k).1)

/-- Keep a finite code, or select one member of a countable pair.

Source: the corresponding-subcode selection in Lemma 7.15, p. 53. -/
def Code.finiteComponent {A : CodeAlphabet.{u}} {L : Set (Ordinal.{v})} {I : Tree L}
    (code : Code A I.Node) (side : Bool) (k : Nat) : Code A I.Node :=
  match code with
  | .finite c => .finite c
  | .countable c => .finite (if side then (c.pairs k).2 else (c.pairs k).1)

private def subaddress {A : CodeAlphabet.{u}} (shape : CodeShape A)
    (side : Bool) (k : Nat) : CodeShape.Address → CodeShape.Address
  | (0, false, path) =>
      match shape with
      | .finite _ => (0, false, path)
      | .countable _ => (k, side, path)
  | _ => rootAddress shape

private theorem Code.finiteComponent_shape {A : CodeAlphabet.{u}} {L : Set (Ordinal.{v})} {I : Tree L}
    (code : Code A I.Node) (side : Bool) (k : Nat) :
    (Code.finiteComponent code side k).shape = subshape code.shape side k := by
  cases code with
  | finite c => rfl
  | countable c =>
    cases side <;> rfl

private theorem subcode_param {A : CodeAlphabet.{u}} {L : Set (Ordinal.{v})} {I : Tree L}
    (code : Code A I.Node) (side : Bool) (k : Nat) (a : CodeShape.Address) :
    (Code.finiteComponent code side k).parameterAt a =
      code.parameterAt (subaddress code.shape side k a) := by
  cases code with
  | finite c =>
    cases a with
    | mk n bp =>
      cases bp with
      | mk b path =>
        cases n with
        | zero => cases b <;> rfl
        | succ n =>
          cases b <;> simp [Code.finiteComponent, Code.parameterAt, Code.shape, Code.parameterList,
            CodeShape.parameterAt, subaddress, rootAddress]
  | countable c =>
    cases a with
    | mk n bp =>
      cases bp with
      | mk b path =>
        cases n with
        | zero =>
          cases b with
          | false =>
            cases side with
            | false =>
              simp [Code.finiteComponent, Code.parameterAt, Code.shape, Code.parameterList,
                CodeShape.parameterAt, CountableCodeShape.parameterAt,
                CountableCode.shape, subaddress]
              rfl
            | true =>
              simp [Code.finiteComponent, Code.parameterAt, Code.shape, Code.parameterList,
                CodeShape.parameterAt, CountableCodeShape.parameterAt,
                CountableCode.shape, subaddress]
              rfl
          | true =>
            simpa [Code.finiteComponent, Code.parameterAt, Code.shape, Code.parameterList,
              CodeShape.parameterAt, CountableCodeShape.parameterAt, CountableCode.parameterList,
              CountableCode.shape, subaddress, rootAddress] using
              (code_rootAddress (Code.countable c)).symm
        | succ n =>
          cases b <;>
            simpa [Code.finiteComponent, Code.parameterAt, Code.shape, Code.parameterList,
              CodeShape.parameterAt, CountableCodeShape.parameterAt, CountableCode.parameterList,
              CountableCode.shape, subaddress, rootAddress] using
              (code_rootAddress (Code.countable c)).symm



/-- Corresponding finite components of similar tuples are similar.

Source: Lemma 7.15, p. 53. Equal shapes give the same address selection; Lemma 3.8
restricts the joint quantifier-free type along that selection. Invalid selected
addresses are mapped to a shape-dependent invalid address, which always denotes
the root. Thus padding and relations across different code blocks are preserved. -/
theorem Code.finiteComponent_similar {A : CodeAlphabet.{u}} {L : Set (Ordinal.{v})} {I : Tree L}
    {n : Nat} (codes codes' : Fin n → Code A I.Node)
    (h : CodeTupleSimilarFin codes codes')
    (side : Fin n → Bool) (k : Fin n → Nat) :
    CodeTupleSimilarFin
      (fun i => Code.finiteComponent (codes i) (side i) (k i))
      (fun i => Code.finiteComponent (codes' i) (side i) (k i)) := by
  rcases h with ⟨hshape, hq⟩
  constructor
  · intro i
    rw [Code.finiteComponent_shape, Code.finiteComponent_shape, hshape]
  · let sel : (Fin n × CodeShape.Address) → (Fin n × CodeShape.Address) :=
      fun p => (p.1, subaddress (codes p.1).shape (side p.1) (k p.1) p.2)
    have haddr : ∀ (p : Fin n × CodeShape.Address),
        subaddress (codes' p.1).shape (side p.1) (k p.1) p.2 =
          subaddress (codes p.1).shape (side p.1) (k p.1) p.2 := by
      intro p
      rw [hshape p.1]
    have hv1 : Code.jointParameterValues (fun i => Code.finiteComponent (codes i) (side i) (k i)) =
        Code.jointParameterValues codes ∘ sel := by
      funext p
      exact subcode_param (codes p.1) (side p.1) (k p.1) p.2
    have hv2 : Code.jointParameterValues (fun i => Code.finiteComponent (codes' i) (side i) (k i)) =
        Code.jointParameterValues codes' ∘ sel := by
      funext p
      dsimp [Code.jointParameterValues, Function.comp, sel]
      rw [← haddr p]
      exact subcode_param (codes' p.1) (side p.1) (k p.1) p.2
    rw [hv1, hv2]
    simpa only [Tree.qftp] using
      (Tree.qftp_restrictions I).2 I
        (fun p : Empty => p.elim) (fun p : Empty => p.elim)
        (Code.jointParameterValues codes) (Code.jointParameterValues codes') sel hq


end Paper
