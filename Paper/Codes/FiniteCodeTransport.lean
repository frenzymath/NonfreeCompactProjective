import Paper.BooleanAlgebra.CodeRepresentation

/-! # Transporting finite codes along a map of parameter trees

Source: the inclusion paragraph of Proposition 7.21, printed p. 56 of
`literature/nonfree_tree_algebra_lecture.pdf`, using Definitions 3.19–3.22.
-/

namespace Paper

universe u u' v w

namespace FiniteCode

/-- Replacing node variables leaves the finite shape unchanged. Source: Definition 3.19. -/
theorem relabel_shape {A : CodeAlphabet.{v}} {J : Type u} {K : Type u'}
    (f : J → K) (t : FiniteCode A J) : FiniteCode.shape (t.relabel f) = t.shape := by
  induction t with
  | var => rfl
  | func s ts ih =>
    simp only [FirstOrder.Language.Term.relabel, shape]
    congr 1
    funext i
    exact ih i

/-- Relabeling a code applies the node map at exactly its existing parameter paths.
Source: Definition 3.19, p. 18; proof by induction on the finite code and its path. -/
theorem relabel_parameterAt {A : CodeAlphabet.{v}} {J : Type u} {K : Type u'}
    (f : J → K) (t : FiniteCode A J) (p : List Nat) :
    FiniteCodeShape.parameterAt (FiniteCode.shape (t.relabel f))
        (FiniteCode.parameterList (t.relabel f)) p =
      (FiniteCodeShape.parameterAt t.shape t.parameterList p).map f := by
  induction t generalizing p with
  | var j => cases p <;> rfl
  | @func n s ts ih =>
    cases p with
    | nil =>
      simp only [FirstOrder.Language.Term.relabel, shape, parameterList]
      erw [FiniteCodeShape.parameterAt.eq_2, FiniteCodeShape.parameterAt.eq_2]
      rfl
    | cons i p =>
      simp only [FirstOrder.Language.Term.relabel, shape, parameterList]
      erw [FiniteCodeShape.parameterAt.eq_2, FiniteCodeShape.parameterAt.eq_2]
      dsimp only
      split
      · exact ih _ _
      · rfl

/-- The padded parameter tuple is transported too, provided the map fixes the root.
Source: Definitions 3.19–3.20; invalid addresses are precisely root padding. -/
theorem relabel_code_parameterAt
    {L : Set (Ordinal.{u})} {I : Tree L}
    {L' : Set (Ordinal.{u'})} {J : Tree L'} {A : CodeAlphabet.{v}}
    (f : I.Node → J.Node) (hf : f I.root = J.root)
    (t : FiniteCode A I.Node) (a : CodeShape.Address) :
    (Code.finite (t.relabel f)).parameterAt a = f ((Code.finite t).parameterAt a) := by
  rcases a with ⟨n, b, p⟩
  cases b
  · by_cases hn : n = 0
    · subst n
      simp only [Code.parameterAt, CodeShape.parameterAt, Code.shape, Code.parameterList]
      erw [relabel_parameterAt]
      change (match (FiniteCodeShape.parameterAt t.shape t.parameterList p).map f with
        | some j => j | none => J.root) =
        f (match FiniteCodeShape.parameterAt t.shape t.parameterList p with
          | some i => i | none => I.root)
      cases FiniteCodeShape.parameterAt t.shape t.parameterList p <;> simp [hf]
    · simp [Code.parameterAt, CodeShape.parameterAt, Code.shape, hn, hf]
  · exact hf.symm

end FiniteCode

namespace CodeRepresentation

/-- A finite code assignment can be written using an actual finite-code function.
Source: Definition 3.18; eliminate the impossible countable case at each element. -/
theorem exists_finite_form {L : Set (Ordinal.{u})} {I : Tree L}
    {A : CodeAlphabet.{v}} {B : Type w} (c : Assignment I A B)
    (hc : ∀ b, (c b).IsFinite) :
    ∃ r : B → FiniteCode A I.Node, ∀ b, Code.finite (r b) = c b := by
  have h (b : B) : ∃ t, Code.finite t = c b := by
    cases he : c b with
    | finite t => exact ⟨t, rfl⟩
    | countable t => exact (show False from by simpa [he, Code.IsFinite] using hc b).elim
  exact Classical.axiomOfChoice h

/-- A root-preserving map reflecting parameter types transports finite ordinary codes.

Source: Proposition 7.21, inclusion paragraph, p. 56. Relabel every node variable;
shapes stay equal, and the joint parameter tuple is the image of the old tuple,
including root padding. Reflection of types gives the old similarity test, to
which ordinariness applies. There is no injectivity or nontriviality assumption
on the Boolean algebra, and the slot type of the parameter tuple may be infinite. -/
theorem ordinary_relabel_finite
    {L : Set (Ordinal.{u})} {I : Tree L}
    {L' : Set (Ordinal.{u'})} {J : Tree L'} {A : CodeAlphabet.{v}}
    {B : Type w} [BooleanAlgebra B]
    (f : I.Node → J.Node) (hf : f I.root = J.root)
    (htype : ∀ {ι : Type} (x y : ι → I.Node),
      Tree.qftp (f ∘ x) = Tree.qftp (f ∘ y) → Tree.qftp x = Tree.qftp y)
    (r : B → FiniteCode A I.Node)
    (hr : IsOrdinary (fun b ↦ Code.finite (r b))) :
    IsOrdinary (fun b ↦ Code.finite ((r b).relabel f)) := by
  intro n x y hs
  apply hr x y
  constructor
  · intro i
    simpa only [Code.shape, FiniteCode.relabel_shape] using hs.1 i
  · apply htype
    have hx : Code.jointParameterValues (fun i ↦ Code.finite ((r (x i)).relabel f)) =
        f ∘ Code.jointParameterValues (fun i ↦ Code.finite (r (x i))) := by
      funext p
      exact FiniteCode.relabel_code_parameterAt f hf _ _
    have hy : Code.jointParameterValues (fun i ↦ Code.finite ((r (y i)).relabel f)) =
        f ∘ Code.jointParameterValues (fun i ↦ Code.finite (r (y i))) := by
      funext p
      exact FiniteCode.relabel_code_parameterAt f hf _ _
    exact hx ▸ hy ▸ hs.2

end CodeRepresentation
end Paper
