import Paper.Tree.QuantifierFreeType
import Paper.Tree.InitialSegmentShape
import Paper.Tree.RestrictionShape
import Paper.ModelTheory.QuantifierFreeSubstitution

/-!
# Assembling definitions of mixed tree relations

Source: the mixed atomic checks of Lemma 4.14, pp. 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

open FirstOrder.Language FirstOrder.Language.Structure

/-- Equality, prefix equality, and sibling order suffice to define all mixed
binary relations on a restriction-closed family of nonroot fixed nodes.
Source: Lemma 4.14, pp. 29–30.

Proof: initial segment is equality unless its first argument is the root.
Prefix and sibling formulas are the supplied formulas. Successor is restriction
equality and inequality with the original argument. In the orientation with
varying second argument substitute its restriction for the free singleton in
the equality formula; restrictions preserve the varying domain. In the other
orientation use the equality formula of the restricted fixed node. Substitution,
conjunction, disjunction, and negation preserve quantifier-freeness. -/
theorem mixed_definitions_of_primitive_definitions
    {L : Set (Ordinal.{u})} {I : Paper.Tree L} (K S : Set I.Node)
    (hK : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K)
    (hS : ∀ s ∈ S, ∀ (i : ℕ) (m : Fin 3), s.restrict i m ∈ S)
    (hnonroot : ∀ s ∈ S, s ≠ I.root) (P : List I.Node)
    (hEq : ∀ s ∈ S, ∃ E : QFFormula Unit (Fin P.length),
      ∀ y : K, s = y.val ↔ E.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get))
    (hPrefix : ∀ s ∈ S, ∀ i, ∃ F : QFFormula Unit (Fin P.length),
      ∀ y : K, s.EqualPrefix i y.val ↔
        F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get))
    (hSibling : ∀ s ∈ S, ∃ F G : QFFormula Unit (Fin P.length),
      ∀ y : K,
        (s.SiblingLess y.val ↔ F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get)) ∧
        (y.val.SiblingLess s ↔ G.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get))) :
    ∀ s ∈ S, ∃ E : QFFormula Unit (Fin P.length),
      (∀ y : K, s = y.val ↔ E.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get)) ∧
      ∀ r : RelationSymbol 2, ∃ F G : QFFormula Unit (Fin P.length), ∀ y : K,
        (RelMap (L := language) r ![s, y.val] ↔
          F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get)) ∧
        (RelMap (L := language) r ![y.val, s] ↔
          G.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get)) := by
  intro s hs
  obtain ⟨E, hE⟩ := hEq s hs
  refine ⟨E, hE, ?_⟩
  intro r
  cases r with
  | initialSegment =>
      let a : language.Term ((Unit ⊕ Fin P.length) ⊕ Fin 0) := .var (.inl (.inl ()))
      let o : language.Term ((Unit ⊕ Fin P.length) ⊕ Fin 0) := .func .root Fin.elim0
      let R : QFFormula Unit (Fin P.length) :=
        ⟨a.bdEqual o, (BoundedFormula.IsAtomic.equal a o).isQF⟩
      refine ⟨E, ⟨R.val ⊔ E.val, R.property.sup E.property⟩, ?_⟩
      intro y
      change (s.IsInitialSegment y.val ↔ _) ∧ (y.val.IsInitialSegment s ↔ _)
      rw [Node.isInitialSegment_iff_root_or_eq, Node.isInitialSegment_iff_root_or_eq]
      have hR : R.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get) ↔ y.val = I.root :=
        Iff.rfl
      simp only [hnonroot s hs, false_or, Formula.realize_sup, hR, ← hE y]
      exact ⟨trivial, or_congr Iff.rfl eq_comm⟩
  | equalPrefix i =>
      obtain ⟨F, hF⟩ := hPrefix s hs i
      refine ⟨F, F, fun y ↦ ?_⟩
      change (s.EqualPrefix i y.val ↔ _) ∧ (y.val.EqualPrefix i s ↔ _)
      exact ⟨hF y, eq_comm.trans (hF y)⟩
  | siblingLess =>
      exact hSibling s hs
  | successor i m =>
      obtain ⟨D, hD⟩ := hEq (s.restrict i m) (hS s hs i m)
      let σ : Unit ⊕ Fin P.length → language.Term (Unit ⊕ Fin P.length) :=
        Sum.elim (fun _ ↦ .func (.restrict i m) (fun _ ↦ .var (.inl ())))
          (fun p ↦ .var (.inr p))
      let E' : QFFormula Unit (Fin P.length) := ⟨E.val.subst σ, E.property.subst σ⟩
      refine ⟨⟨E'.val ⊓ E.val.not, E'.property.inf E.property.not⟩,
        ⟨D.val ⊓ E.val.not, D.property.inf E.property.not⟩, ?_⟩
      intro y
      let z : K := ⟨y.val.restrict i m, hK y.val y.property i m⟩
      have hsubst : E'.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) P.get) ↔
          E.val.Realize (Sum.elim (fun _ : Unit ↦ z.val) P.get) := by
        change (E.val.subst σ).Realize _ default ↔ _
        rw [BoundedFormula.realize_subst]
        have hv : (fun a ↦ (σ a).realize (Sum.elim (fun _ : Unit ↦ y.val) P.get)) =
            Sum.elim (fun _ : Unit ↦ z.val) P.get := by
          funext v
          cases v <;> rfl
        rw [hv]
        rfl
      change (s.IsSuccessor i m y.val ↔ _) ∧ (y.val.IsSuccessor i m s ↔ _)
      rw [Node.isSuccessor_iff, Node.isSuccessor_iff]
      simp only [Formula.realize_inf, Formula.realize_not, hsubst, ← hE z, ← hE y, ← hD y]
      exact ⟨Iff.rfl, and_congr eq_comm (not_congr eq_comm)⟩

end Paper.Tree
