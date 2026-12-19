import Paper.Tree.QuantifierFreeType
import Paper.ModelTheory.QuantifierFreeSubstitution

/-!
# Substituting terms in quantifier-free type records

Source: Definition 3.6 and the name-substitution argument of Lemma 3.8, pages 13–14,
of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u v w v'

open FirstOrder.Language

/-- Equality of quantifier-free types is preserved by evaluating any family of terms
in the tuple names and the fixed parameter names.
Source: Definition 3.6 and Lemma 3.8, pages 13–14.

Proof: Substitute the chosen term for each new tuple name and the unchanged parameter
variable for each parameter name in a test formula. Induction on quantifier-freeness
shows that substitution preserves it. Mathlib's realization-of-substitution identity
identifies the substituted test with the original test on the evaluated tuple. Apply
the given equality of truth records. Terms and names may repeat, and all name types
may be empty. -/
theorem qftpWith_realize_terms {L : Set (Ordinal.{u})} {I : Paper.Tree L}
    {ι : Type v} {π : Type w} {κ : Type v'} (params : π → I.Node)
    (a a' : ι → I.Node) (terms : κ → language.Term (ι ⊕ π))
    (h : qftpWith params a = qftpWith params a') :
    qftpWith params (fun k ↦ (terms k).realize (Sum.elim a params)) =
      qftpWith params (fun k ↦ (terms k).realize (Sum.elim a' params)) := by
  let tf : κ ⊕ π → language.Term (ι ⊕ π) :=
    Sum.elim terms (fun p ↦ .var (.inr p))
  ext φ
  let ψ : QFFormula ι π := ⟨φ.val.subst tf, φ.property.subst tf⟩
  have hψ : ψ ∈ qftpWith params a ↔ ψ ∈ qftpWith params a' := by rw [h]
  change (φ.val.subst tf).Realize (Sum.elim a params) default ↔
    (φ.val.subst tf).Realize (Sum.elim a' params) default at hψ
  simp only [BoundedFormula.realize_subst] at hψ
  have assignments (b : ι → I.Node) :
      (fun z ↦ (tf z).realize (Sum.elim b params)) =
        Sum.elim (fun k ↦ (terms k).realize (Sum.elim b params)) params := by
    funext z
    cases z <;> rfl
  simpa only [assignments a, assignments a', qftpWith, Set.mem_ofPred_eq,
    Formula.Realize] using hψ

end Paper.Tree
