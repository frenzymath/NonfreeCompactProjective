import Paper.Tree.QuantifierFreeType

/-!
# Pulling back the slot and parameter names of a type

Source: Definition 3.6 and the relabeling argument in the proof of Lemma 4.19,
pp. 13 and 33--34 of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u v w v' w'

/-- Equal quantifier-free records remain equal after any fixed selection of slots and
parameter names. Source: Definition 3.6 and the proof of Lemma 4.19, pp. 13 and 33--34.

Proof: relabel a formula by the disjoint sum of the two name maps. Relabeling preserves
quantifier-freeness, and its evaluation is evaluation of the original formula after
composition of the assignments. Apply equality of the original records to that formula.
The maps may repeat names, and all four name types may be empty or infinite. -/
theorem qftpWith_pullback_names
    {L : Set (Ordinal.{u})} {I : Paper.Tree L}
    {ι : Type v} {π : Type w} {κ : Type v'} {σ : Type w'}
    (params params' : π → I.Node) (a a' : ι → I.Node)
    (slots : κ → ι) (names : σ → π)
    (h : qftpWith params a = qftpWith params' a') :
    qftpWith (params ∘ names) (a ∘ slots) =
      qftpWith (params' ∘ names) (a' ∘ slots) := by
  ext φ
  let rename : κ ⊕ σ → ι ⊕ π := Sum.map slots names
  let ψ : QFFormula ι π :=
    ⟨φ.val.relabel rename, φ.property.relabel (Sum.inl ∘ rename)⟩
  have hψ : ψ ∈ qftpWith params a ↔ ψ ∈ qftpWith params' a' := by rw [h]
  change (φ.val.relabel rename).Realize (Sum.elim a params) ↔
    (φ.val.relabel rename).Realize (Sum.elim a' params') at hψ
  rw [FirstOrder.Language.Formula.realize_relabel,
    FirstOrder.Language.Formula.realize_relabel] at hψ
  simpa only [rename, Sum.elim_comp_map, qftpWith, Set.mem_ofPred_eq] using hψ

end Paper.Tree
