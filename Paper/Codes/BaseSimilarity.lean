import Paper.Codes.Stage
import Paper.Tree.FiniteTypeDetermination
import Paper.BooleanAlgebra.CodeRepresentation

/-!
# Reading the original code inside Base

Source: Definition 7.11, printed pp. 49–50, and the base case of Proposition
7.14, p. 52 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u v w x

set_option backward.isDefEq.respectTransparency false

/-- Read shapes made from original symbols in the stage alphabet.
Source: Definition 7.11, pp. 49–50. On shapes outside that original subalphabet
the value is a slot; only the original-symbol case is used below. -/
def FiniteCodeShape.readStageOriginal {A : CodeAlphabet.{u}} :
    FiniteCodeShape (stageCodeAlphabet A) → FiniteCodeShape A
  | .slot => .slot
  | .app ⟨.original s, hs⟩ inputs =>
      .app ⟨s, hs⟩ (fun i ↦ (inputs i).readStageOriginal)
  | .app ⟨.base, _⟩ _ => .slot
  | .app ⟨.insertion _ _ _ _, _⟩ _ => .slot

/-- Including an original code changes no shape information.
Source: Definition 7.11, pp. 49–50. Proof: induction on the finite code. -/
theorem stageCodeInclude_read_shape {A : CodeAlphabet.{u}} {J₀ : Type v} {J : Type w}
    (f : J₀ → J) (c : FiniteCode A J₀) :
    (stageCodeInclude f c).shape.readStageOriginal = c.shape := by
  induction c with
  | var => rfl
  | func s inputs ih =>
      change FiniteCodeShape.app s (fun i ↦ _) = FiniteCodeShape.app s _
      congr 1
      exact funext ih

/-- An included code has the original node at the same valid slot, mapped by
the inclusion; invalid slots stay invalid. Source: Definition 7.11, pp. 49–50.
Proof: simultaneous recursion on the code and its path. -/
theorem stageCodeInclude_parameterAt {A : CodeAlphabet.{u}} {J₀ : Type v} {J : Type w}
    (f : J₀ → J) (c : FiniteCode A J₀) (path : List ℕ) :
    (stageCodeInclude f c).shape.parameterAt (stageCodeInclude f c).parameterList path =
      (c.shape.parameterAt c.parameterList path).map f := by
  induction c generalizing path with
  | var j => cases path <;> rfl
  | @func n s inputs ih =>
      cases path with
      | nil =>
          simp only [stageCodeInclude, FiniteCode.shape, FiniteCode.parameterList]
          simp only [FiniteCodeShape.parameterAt, Option.map_none]
      | cons i rest =>
          simp only [stageCodeInclude, FiniteCode.shape, FiniteCode.parameterList]
          rw [FiniteCodeShape.parameterAt, FiniteCodeShape.parameterAt]
          dsimp only
          split_ifs with hi
          · exact ih _ rest
          · rfl

/-- The node at an original address is recovered one level below Base.
Source: Definition 7.11, pp. 49–50. Root preservation handles invalid addresses,
including the countable-code half of the address type. -/
theorem stageCodeBase_parameterAt {L₀ : Set (Ordinal.{v})} {I₀ : Tree L₀}
    {L : Set (Ordinal.{w})} {I : Tree L} {A : CodeAlphabet.{u}}
    (f : I₀.Node → I.Node) (hroot : f I₀.root = I.root)
    (c : FiniteCode A I₀.Node) (address : CodeShape.Address) :
    (Code.finite (stageCodeBase f c)).parameterAt
      (address.1, address.2.1, 0 :: address.2.2) =
        f ((Code.finite c).parameterAt address) := by
  rcases address with ⟨n, b, path⟩
  cases b with
  | true => exact hroot.symm
  | false =>
      by_cases hn : n = 0
      · subst n
        simp only [Code.parameterAt, Code.shape, Code.parameterList, CodeShape.parameterAt,
          stageCodeBase, FiniteCode.app, FiniteCode.shape, FiniteCode.parameterList,
          ↓reduceDIte]
        rw [FiniteCodeShape.parameterAt]
        simp only [show 0 < (stageCodeAlphabet A).arity .base from Nat.zero_lt_succ 0,
          ↓reduceDIte]
        change (match (stageCodeInclude f c).shape.parameterAt
            (stageCodeInclude f c).parameterList path with
          | some node => node
          | none => I.root) =
            f (match c.shape.parameterAt c.parameterList path with
              | some node => node
              | none => I₀.root)
        rw [stageCodeInclude_parameterAt]
        cases c.shape.parameterAt c.parameterList path <;> simp_all
      · simpa only [Code.parameterAt, Code.shape, Code.parameterList,
          CodeShape.parameterAt, hn, ↓reduceDIte] using hroot.symm

/-- Similar Base-code tuples have similar original tuples.
Source: Definition 7.11, pp. 49–50, and Proposition 7.14's base case, p. 52.
Proof: read original symbols to recover shapes. Select the addresses one level
below Base from the joint types, then reflect the inclusion on finite subtuples.
Finite determination gives reflection for the whole address tuple. -/
theorem stageCodeBase_similar_reflect
    {L₀ : Set (Ordinal.{v})} {I₀ : Tree L₀}
    {L : Set (Ordinal.{w})} {I : Tree L} {A : CodeAlphabet.{u}}
    (f : I₀.Node → I.Node) (hroot : f I₀.root = I.root)
    (htypes : ∀ {n : ℕ} (a b : Fin n → I₀.Node),
      Tree.qftp (f ∘ a) = Tree.qftp (f ∘ b) → Tree.qftp a = Tree.qftp b)
    {n : ℕ} (a b : Fin n → FiniteCode A I₀.Node)
    (h : CodeTupleSimilarFin (fun i ↦ Code.finite (stageCodeBase f (a i)))
      (fun i ↦ Code.finite (stageCodeBase f (b i)))) :
    CodeTupleSimilarFin (fun i ↦ Code.finite (a i)) (fun i ↦ Code.finite (b i)) := by
  constructor
  · intro i
    have hs := h.1 i
    change CodeShape.finite (FiniteCodeShape.app _ _) =
      CodeShape.finite (FiniteCodeShape.app _ _) at hs
    injection hs with hs
    have hi : (stageCodeInclude f (a i)).shape = (stageCodeInclude f (b i)).shape := by
      simp only [FiniteCodeShape.app.injEq, heq_eq_eq, true_and] at hs
      have hi := hs
      exact congrFun hi ⟨0, Nat.zero_lt_succ 0⟩
    exact congrArg CodeShape.finite
      ((stageCodeInclude_read_shape f (a i)).symm.trans
        ((congrArg FiniteCodeShape.readStageOriginal hi).trans
          (stageCodeInclude_read_shape f (b i))))
  · let select : Fin n × CodeShape.Address → Fin n × CodeShape.Address :=
      fun p ↦ (p.1, p.2.1, p.2.2.1, 0 :: p.2.2.2)
    have ht := (Tree.qftp_restrictions I).2 I Empty.elim Empty.elim
      _ _ select h.2
    have ha : (Code.jointParameterValues
        (fun i ↦ Code.finite (stageCodeBase f (a i)))) ∘ select =
        f ∘ Code.jointParameterValues (fun i ↦ Code.finite (a i)) := by
      funext p
      exact stageCodeBase_parameterAt f hroot (a p.1) p.2
    have hb : (Code.jointParameterValues
        (fun i ↦ Code.finite (stageCodeBase f (b i)))) ∘ select =
        f ∘ Code.jointParameterValues (fun i ↦ Code.finite (b i)) := by
      funext p
      exact stageCodeBase_parameterAt f hroot (b p.1) p.2
    rw [ha, hb] at ht
    exact Tree.qftp_eq_of_map_eq_of_finite f htypes _ _ ht

/-- Wrapping an ordinary finite-code assignment in Base preserves ordinariness
when the node inclusion fixes the root and reflects finite tuple types.
Source: Definition 7.11, p. 50, and the base case of Proposition 7.14, p. 52.
Proof: reflect similarity by the preceding result and apply the old ordinary
property to the unchanged Boolean elements and terms. -/
theorem CodeRepresentation.IsOrdinary.stageCodeBase
    {L₀ : Set (Ordinal.{v})} {I₀ : Tree L₀}
    {L : Set (Ordinal.{w})} {I : Tree L} {A : CodeAlphabet.{u}}
    {B : Type x} [BooleanAlgebra B]
    (c : B → FiniteCode A I₀.Node)
    (hc : CodeRepresentation.IsOrdinary (fun a ↦ Code.finite (c a)))
    (f : I₀.Node → I.Node) (hroot : f I₀.root = I.root)
    (htypes : ∀ {n : ℕ} (a b : Fin n → I₀.Node),
      Tree.qftp (f ∘ a) = Tree.qftp (f ∘ b) → Tree.qftp a = Tree.qftp b) :
    CodeRepresentation.IsOrdinary (fun a ↦ Code.finite (stageCodeBase f (c a))) := by
  intro n a b h
  exact hc a b (stageCodeBase_similar_reflect f hroot htypes _ _ h)

end Paper
