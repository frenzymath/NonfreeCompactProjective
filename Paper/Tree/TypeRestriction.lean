import Paper.Tree.QuantifierFreeType

/-!
# Restricting the tree or the names of a quantifier-free type

Source: Lemma 3.8, section 3.4, page 14 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The first assertion compares one tuple and its fixed parameter names in a subtree and
the ambient tree. The second selects corresponding tuple positions while retaining the
parameter names. Both use the existing truth records of Definition 3.6.
-/

namespace Paper

universe u u' v v' w

/-- Restricting the ambient tree or selecting corresponding names preserves the
quantifier-free type (Lemma 3.8, section 3.4, page 14 of
`literature/nonfree_tree_algebra_lecture.pdf`).

In the first assertion, `J` is already a tree, so it contains the root and is closed
under every total restriction. Its inclusion in `I` is the only additional hypothesis.
The same slot and parameter names are used on both sides; their values are included
by the underlying raw nodes. In the second assertion, `select` can repeat positions
and can have an arbitrary, including infinite or empty, domain. Parameter names keep
their given interpretations on each side. The comparison is valid in different trees
as well, since the formula syntax is common to all trees.

Proof: For the first assertion, let `e : J.Node -> I.Node` be the indicated inclusion.
It is injective because equality in either subtype is equality of underlying raw nodes.
It sends the root to the root and commutes with restrictions: both operations have
the same underlying raw-node values, and closure supplies membership in `J`.
Induction on terms therefore gives `e(t evaluated in J) = t evaluated in I` for
the included assignment. Length, entries and raw prefixes are inherited from the raw
nodes, so finite-level, omega-level, initial-segment, equal-prefix and sibling-order
tests have the same answers. The successor test asks for a triple at the indicated
position and equality with a restriction; both conditions are preserved and reflected.
Logical equality is preserved and reflected by injectivity of `e`. Thus all atomic
formulas agree. Falsum agrees, and implication preserves agreement of its two operands.
Induction on the quantifier-free predicate gives agreement of every formula, hence
extensional equality of the truth-record sets.

For the second assertion, relabel every slot name `k` by `select k`, and leave every
parameter name fixed. Relabel terms recursively, retaining root and restriction symbols,
and relabel atomic and Boolean formulas in the same way. This preserves the
quantifier-free predicate. Induction on terms and then formulas shows that evaluation
of the original formula on a selected tuple equals evaluation of its relabeling on
the original tuple. This holds separately in each tree with its own fixed parameter
interpretation. The hypothesized equality of types gives agreement on every relabeled
formula. Consequently the two selected truth records agree on every formula and are
equal. The argument uses neither injectivity of `select` nor finiteness of any name set.
-/
theorem Tree.qftp_restrictions {L : Set (Ordinal.{u})} (I : Tree L) :
    (∀ {ι : Type v} {π : Type w} (J : Tree L) (h : J.carrier ⊆ I.carrier)
      (params : π → J.Node) (tuple : ι → J.Node),
      Tree.qftpWith params tuple =
        Tree.qftpWith
          (fun p ↦ (⟨(params p).val, h (params p).property⟩ : I.Node))
          (fun j ↦ (⟨(tuple j).val, h (tuple j).property⟩ : I.Node))) ∧
    (∀ {L' : Set (Ordinal.{u'})} (J : Tree L')
      {ι : Type v} {κ : Type v'} {π : Type w}
      (params : π → I.Node) (params' : π → J.Node)
      (tuple : ι → I.Node) (tuple' : ι → J.Node) (select : κ → ι),
      Tree.qftpWith params tuple = Tree.qftpWith params' tuple' →
        Tree.qftpWith params (tuple ∘ select) = Tree.qftpWith params' (tuple' ∘ select)) := by
  constructor
  · intro ι π J h params tuple
    let e : Tree.language.Embedding J.Node I.Node :=
      { toFun := fun x ↦ ⟨x.val, h x.property⟩
        inj' := by
          intro a b hab
          exact Subtype.ext (congrArg (fun x : I.Node ↦ x.val) hab)
        map_fun' := by
          intro n f xs
          cases f <;> rfl
        map_rel' := by
          intro n r xs
          cases r <;> try rfl
          rename_i i m
          change Tree.Node.IsSuccessor i m
            (⟨(xs 0).val, h (xs 0).property⟩ : I.Node)
            (⟨(xs 1).val, h (xs 1).property⟩ : I.Node) ↔
              Tree.Node.IsSuccessor i m (xs 0) (xs 1)
          simp only [Tree.Node.IsSuccessor, Tree.Node.restrict, Subtype.ext_iff] }
    ext φ
    change φ.val.Realize (Sum.elim tuple params) ↔
      φ.val.Realize (Sum.elim (e ∘ tuple) (e ∘ params))
    have hx : e ∘ (default : Fin 0 → J.Node) = (default : Fin 0 → I.Node) :=
      Subsingleton.elim _ _
    simpa only [FirstOrder.Language.Formula.Realize, Sum.comp_elim, hx] using
      (φ.property.realize_embedding e (v := Sum.elim tuple params) (xs := default)).symm
  · intro L' J ι κ π params params' tuple tuple' select h
    ext φ
    change φ.val.Realize (Sum.elim (tuple ∘ select) params) ↔
      φ.val.Realize (Sum.elim (tuple' ∘ select) params')
    let names : κ ⊕ π → ι ⊕ π := Sum.map select id
    let ψ : Tree.QFFormula ι π :=
      ⟨φ.val.relabel names, φ.property.relabel (Sum.inl ∘ names)⟩
    have hψ : ψ ∈ Tree.qftpWith params tuple ↔ ψ ∈ Tree.qftpWith params' tuple' := by
      rw [h]
    change (φ.val.relabel names).Realize (Sum.elim tuple params) ↔
      (φ.val.relabel names).Realize (Sum.elim tuple' params') at hψ
    rw [FirstOrder.Language.Formula.realize_relabel,
      FirstOrder.Language.Formula.realize_relabel] at hψ
    have ha : Sum.elim tuple params ∘ names = Sum.elim (tuple ∘ select) params := by
      funext a
      cases a <;> rfl
    have hb : Sum.elim tuple' params' ∘ names = Sum.elim (tuple' ∘ select) params' := by
      funext a
      cases a <;> rfl
    simpa only [ha, hb] using hψ

end Paper
