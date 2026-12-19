import Paper.Tree.TypeRestriction
import Paper.ModelTheory.QFRestriction

/-!
# Finite subtuples determine a quantifier-free tree type

Source: Proposition 3.7 and Lemma 3.8, printed p. 14 of
`literature/nonfree_tree_algebra_lecture.pdf`. Every formula uses finitely many
names, even when the tuple itself has an infinite index type.
-/

namespace Paper.Tree

universe u u' v

/-- Equality on all corresponding finite subtuples determines the full type.
Source: Proposition 3.7 and Lemma 3.8, p. 14. Proof: enumerate the finite free
names of a test formula, restrict that formula to these names, and apply the
hypothesis to the enumerated tuple. Realization of the restricted formula is
exactly realization of the original formula. Empty supports are allowed. -/
theorem qftp_eq_of_finite_restrictions
    {L : Set (Ordinal.{u})} {I : Tree L}
    {L' : Set (Ordinal.{u'})} {J : Tree L'} {ι : Type v}
    (a : ι → I.Node) (b : ι → J.Node)
    (h : ∀ (n : ℕ) (select : Fin n → ι),
      qftp (a ∘ select) = qftp (b ∘ select)) : qftp a = qftp b := by
  classical
  ext φ
  let e := Fintype.equivFin φ.val.freeVarFinset
  let select : Fin (Fintype.card φ.val.freeVarFinset) → ι :=
    fun i ↦ Sum.elim id Empty.elim (e.symm i).val
  let ψ : QFFormula (Fin (Fintype.card φ.val.freeVarFinset)) Empty :=
    ⟨φ.val.restrictFreeVar (fun x ↦ Sum.inl (e x)),
      φ.property.restrictFreeVar _⟩
  have hψ := Set.ext_iff.mp (h _ select) ψ
  change ψ.val.Realize (Sum.elim (a ∘ select) Empty.elim) ↔
    ψ.val.Realize (Sum.elim (b ∘ select) Empty.elim) at hψ
  change φ.val.Realize (Sum.elim a Empty.elim) ↔
    φ.val.Realize (Sum.elim b Empty.elim)
  have ha : ψ.val.Realize (Sum.elim (a ∘ select) Empty.elim) ↔
      φ.val.Realize (Sum.elim a Empty.elim) := by
    apply FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
    intro x
    simp only [Sum.elim_inl, Function.comp_apply, select, Equiv.symm_apply_apply]
    rcases x.val with i | e
    · rfl
    · exact e.elim
  have hb : ψ.val.Realize (Sum.elim (b ∘ select) Empty.elim) ↔
      φ.val.Realize (Sum.elim b Empty.elim) := by
    apply FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
    intro x
    simp only [Sum.elim_inl, Function.comp_apply, select, Equiv.symm_apply_apply]
    rcases x.val with i | e
    · rfl
    · exact e.elim
  exact ha.symm.trans (hψ.trans hb)

/-- A node map reflecting equality of finite tuple types also reflects it on
arbitrarily indexed tuples. Source: the finite-name argument of Proposition
3.7, p. 14. Restrict the image types to each finite selection, reflect there,
and use finite determination. This includes repeated and empty selections. -/
theorem qftp_eq_of_map_eq_of_finite
    {L : Set (Ordinal.{u})} {I : Tree L}
    {L' : Set (Ordinal.{u'})} {J : Tree L'} (f : I.Node → J.Node)
    (hf : ∀ {n : ℕ} (a b : Fin n → I.Node),
      qftp (f ∘ a) = qftp (f ∘ b) → qftp a = qftp b)
    {ι : Type v} (a b : ι → I.Node)
    (h : qftp (f ∘ a) = qftp (f ∘ b)) : qftp a = qftp b := by
  apply qftp_eq_of_finite_restrictions a b
  intro n select
  apply hf
  exact (qftp_restrictions J).2 J Empty.elim Empty.elim (f ∘ a) (f ∘ b) select h

end Paper.Tree
