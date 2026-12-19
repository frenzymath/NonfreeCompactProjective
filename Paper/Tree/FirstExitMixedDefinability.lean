import Paper.Tree.FirstExitPrimitiveDefinability
import Paper.Tree.FirstExitCutValues
import Paper.Tree.MixedRelationDefinitions
import Paper.Tree.OmittedCutClosure

/-!
# Defining mixed comparisons by the first-exit list

Source: Lemma 4.14, pages 29–30, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

open FirstOrder.Language.Structure

/-- At a specified first-exit level, at most `3 * k + 4` cut names make equality
and both orientations of every mixed binary relation quantifier-free definable.
Source: Lemma 4.14, pages 29–30, the first exit and the mixed atomic tests.

Proof: Put `J = J_gamma` and `K = J_gamma[beta]`. Restriction monotonicity of tagged
support makes K closed under every restriction, so every term on cut nodes stays in K.
Suppose `w` is outside `K`. By restriction composition, every term on `w` has value `w`
or one restriction of `w`, and restrictions fix the root. The hypotheses supply the least
natural level
`k` for which one of `r_m = Res_k^m(w)`, `m < 3`, is outside `K`. For a finite node the
restriction at its last scalar returns the node itself. For a branch, every label and
its tag occur in finite restrictions, so all restrictions being inside would imply
that the branch is inside. All entries before `k` are triples, and every earlier
restriction is in `K`. If the entry at `k` is a triple, no node in `K` extends the raw
prefix of `w` of length `k + 1`: such a node has the same tag and contains all labels
of each `r_m`, including one outside the cut. Every later genuine restriction retains
this excluded prefix and is outside. If the entry at `k` is a scalar, it is the last
entry and all three `r_m` equal `w`; there are no later genuine restrictions.

Choose `q` in `K` of length `k + 1` and raw prefix `w` of length `k`. When `k > 0`,
the earlier restrictions contain the tag and all labels of this prefix; append the
unshifted scalar zero in the same summand. Every finite node is allowed, and zero is
below `beta`. When `k = 0`, use the scalar-zero length-one node in a block tagged by
an element of `{0,1}` different from `gamma`. Its support lies below `theta ≤ beta`.
Length-one nodes in different blocks still share the empty prefix.

Put the `3k` earlier restrictions in the list, in order of level and choice, followed
by `q`. For each `m`, use one of three cases. (a) If `r_m` is inside, append `r_m`.
(b) If it is outside and has a strictly larger sibling in `K`, append the least such
sibling `d_m`. (c) Otherwise append nothing. The sibling fibre of length `k + 1` and
prefix `w` of length `k` is well-ordered by its last ordinal, including across blocks
when `k = 0`, so the least sibling exists in case (b). This gives at most `3k + 4`
entries in `K`. Retain repeated entries. Also retain the length of `w`, `k`, and the
three case labels as metadata when counting records; they need not be parameter names.

Here is how this record decides every mixed atomic test between a term value `s` from
`w` and a term value `y` in `K`. An inside value `s` is one of the named earlier
restrictions or a case-(a) value; equality is equality to its name. All other `s` are
outside and unequal to `y`. Every such `s` is nonroot. The root is the only possible
proper initial segment among nodes, since a nonroot finite node ends in a scalar and
cannot be a proper prefix of a longer node. Thus `s` is an initial segment of `y`
exactly when they are equal, and `y` is an initial segment of `s` exactly when `y`
is the root or equals `s`.

The prefix test at zero is always true. At a positive index `i`, if the length of `s`
is at most `i`, its truncated prefix is itself, and prefix equality reduces to equality:
a longer node's prefix ends in a triple, whereas `s` ends in a scalar. If the length
of `s` exceeds `i`, its prefix is that of `w`. For `i < k`, compare `y` with the named
`Res_i^0(w)`; for `i = k`, compare it with `q`. For `i > k`, equality is impossible:
a shorter truncated node has the wrong length, a node of length `i` ends in a scalar,
and a longer matching node would extend the excluded prefix. These tests are symmetric.

An infinite `s` has no sibling comparison. For length `i + 1`, require that `y` have
that length and the same prefix at `i`. If `i < k`, use the named restriction; if
`i > k`, the prefix is excluded. At `i = k`, membership in the fibre is tested by
the level predicate and prefix equality with `q`. In case (a), use the name `r_m`.
In case (b), a cut sibling never equals `r_m` and none lies strictly between it and
`d_m`, so `y <_1 r_m` iff `y <_1 d_m`, and `r_m <_1 y` iff `y = d_m` or
`d_m <_1 y`. In case (c), every cut sibling lies below `r_m`. Outside the fibre,
both comparisons are false. This also covers a scalar at level `k`.

The length of `w` determines all level tests on its term values. A successor test
`Suc_i,m(x,z)` is equivalent to `x = Res_i^m(z)` and `x ≠ z`, since restriction
strictly shortens precisely at a triple. Normalize nested restrictions using composition;
restrictions on cut terms remain in `K`. Hence successor tests in either orientation
also reduce to the equality tests just described.

For each normalized value `s`, let `E_s` be its equality formula from the named-node
or outside cases above. For a binary relation choose its defining formulas from the
preceding tests: initial segment uses `E_s(y)` in one direction and
`y = root or E_s(y)` in the other; prefix equality uses the indicated prefix test,
equality, true or false; sibling order uses the fibre guard and the named-node
comparisons, with disjunction in case (b). Every guard is a level or prefix atom.
For successor in the order `(s,y)`, substitute `Res_i^m(y)` into `E_s` and conjoin
with `not E_s(y)`. For successor in the order `(y,s)`, use
`E_(Res_i^m(s))(y) and not E_s(y)`; restriction composition supplies the normalized
index of `Res_i^m(s)`. These are quantifier-free formulas with exactly the same named
list, by closure under substitution and finite Boolean operations. All terms on `y`
remain cut nodes, so the equality formulas apply to the substituted values. The
length bound counts `3k` earlier restrictions, one `q`, and at most three witnesses.
At `k=0` there are no earlier restrictions; scalar exits, branch exits and repeated
names satisfy the same construction. This proves the asserted uniform definitions.
-/
theorem omittedTree_first_exit_mixed_definability
    (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u})
    (hθ : (Cardinals.theta.{u}).ord ≤ β) (hβ : β ≤ (Cardinals.lam.{u}).ord)
    (w : (omittedStationaryTree γ).Node) (hw : w ∉ omittedTreeCut γ β)
    (k : ℕ) (hk : (∃ m : Fin 3, w.restrict k m ∉ omittedTreeCut γ β) ∧
      ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ omittedTreeCut γ β) :
    ∃ P : List (omittedTreeCut γ β), P.length ≤ 3 * k + 4 ∧
      ∀ s : (omittedStationaryTree γ).Node,
        (s = w ∨ ∃ i m, s = w.restrict i m) →
        ∃ E : Tree.QFFormula Unit (Fin (P.map Subtype.val).length),
          (∀ y : omittedTreeCut γ β, s = y.val ↔
            E.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
          ∀ r : Tree.RelationSymbol 2,
            ∃ F G : Tree.QFFormula Unit (Fin (P.map Subtype.val).length),
              ∀ y : omittedTreeCut γ β,
                (RelMap (L := Tree.language) r ![s, y.val] ↔
                  F.val.Realize
                    (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
                (RelMap (L := Tree.language) r ![y.val, s] ↔
                  G.val.Realize
                    (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) := by
  obtain ⟨P, hP, hnames, hprimitive⟩ :=
    omittedTree_first_exit_prefix_sibling_definitions γ β hθ hβ w hw k hk
  let I := omittedStationaryTree γ
  let K := omittedTreeCut γ β
  let S : Set I.Node := {s | s = w ∨ ∃ i m, s = w.restrict i m}
  have hK : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K :=
    fun y hy i m ↦ omittedTreeCut_restrict_mem γ β y hy i m
  have hS : ∀ s ∈ S, ∀ (i : ℕ) (m : Fin 3), s.restrict i m ∈ S := by
    rintro s (rfl | ⟨j, n, rfl⟩) i m
    · exact Or.inr ⟨i, m, rfl⟩
    · rw [(Tree.restriction_composition I).1 w i j m n]
      split
      · exact Or.inr ⟨i, m, rfl⟩
      · exact Or.inr ⟨j, n, rfl⟩
  have hwroot : w ≠ I.root := by
    intro he
    exact hw (he ▸ omittedTreeCut_root_mem γ β)
  have hnonroot : ∀ s ∈ S, s ≠ I.root := by
    rintro s (rfl | ⟨i, m, rfl⟩)
    · exact hwroot
    · intro he
      have he' := congrArg Subtype.val he
      rcases w with ⟨v, hv⟩
      cases v with
      | root => exact hwroot rfl
      | terminal ts a =>
          by_cases hi : i < ts.length <;>
            simp [Tree.Node.restrict, RawNode.restrict, hi, I, Tree.root] at he'
      | branch f => simp [Tree.Node.restrict, RawNode.restrict, I, Tree.root] at he'
  have hEq : ∀ s ∈ S,
      ∃ E : Tree.QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
        s = y.val ↔ E.val.Realize
          (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get) := by
    intro s hs
    by_cases hsK : s ∈ K
    · obtain ⟨i, hi, m, he⟩ :=
        Tree.inside_normalized_value_before_exit K hK w hw k hk.1 s hs hsK
      have hmem : s ∈ P.map Subtype.val := by
        rw [he]
        exact hnames i hi m (he ▸ hsK)
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      let a : Tree.language.Term ((Unit ⊕ Fin (P.map Subtype.val).length) ⊕ Fin 0) :=
        .var (.inl (.inr j))
      let b : Tree.language.Term ((Unit ⊕ Fin (P.map Subtype.val).length) ⊕ Fin 0) :=
        .var (.inl (.inl ()))
      refine ⟨⟨a.bdEqual b, (FirstOrder.Language.BoundedFormula.IsAtomic.equal a b).isQF⟩, ?_⟩
      intro y
      change s = y.val ↔ (P.map Subtype.val).get j = y.val
      rw [hj]
    · refine ⟨⟨⊥, FirstOrder.Language.BoundedFormula.isQF_bot⟩, ?_⟩
      intro y
      change s = y.val ↔ False
      exact ⟨fun he ↦ hsK (he ▸ y.property), False.elim⟩
  refine ⟨P, hP, ?_⟩
  exact Tree.mixed_definitions_of_primitive_definitions K S hK hS hnonroot
    (P.map Subtype.val) hEq (fun s hs ↦ (hprimitive s hs).1)
      (fun s hs ↦ (hprimitive s hs).2)

end Paper
