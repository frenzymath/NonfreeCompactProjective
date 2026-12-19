import Paper.Tree.FirstExitMixedDefinability
import Paper.Tree.DefinableMixedControl
import Paper.Tree.OmittedCutClosure

/-!
# Singleton control at a specified first exit

Source: Lemma 4.14, pages 29–30, first-exit record and mixed atomic checks,
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- At a specified first-exit level, a list of at most `3 * k + 4` cut nodes controls
comparisons of the outside node with a single cut node.
Source: Lemma 4.14, pages 29–30, the first exit and the mixed atomic tests.

Proof: Put `J = J_gamma` and `K = J_gamma[beta]`. Restriction monotonicity of tagged
support makes K closed under every restriction, so every term on cut nodes stays in K.
Suppose `w` is outside `K`. By restriction composition, every term on `w` has value `w`
or one restriction of `w`, and restrictions fix the root. The hypotheses supply the least natural level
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

Fix two cut nodes `x` and `x'` with equal singleton types over this list. A joint
atomic test on `(w,x)` uses only `w` and the root, only `x` and the root, or one term
of each kind. The first answers are fixed; the second agree by equality over the list;
the mixed answers agree by the preceding tests. Proposition 3.7 gives equal joint
quantifier-free types. There are `3 * k` earlier restrictions, one prefix witness and
at most three case witnesses, proving the asserted bound. At `k = 0` there are no
earlier restrictions; a scalar exit and a branch exit are both covered. No cardinal
bound on the size of the cut, or on the length of the outside node, is required.
-/
theorem omittedTree_first_exit_singleton_control
    (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u})
    (hθ : (Cardinals.theta.{u}).ord ≤ β) (hβ : β ≤ (Cardinals.lam.{u}).ord)
    (w : (omittedStationaryTree γ).Node) (hw : w ∉ omittedTreeCut γ β)
    (k : ℕ) (hk : (∃ m : Fin 3, w.restrict k m ∉ omittedTreeCut γ β) ∧
      ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ omittedTreeCut γ β) :
    ∃ P : List (omittedTreeCut γ β), P.length ≤ 3 * k + 4 ∧
      ∀ x x' : omittedTreeCut γ β,
        Tree.qftpOverList (fun _ : Unit ↦ x.val) (P.map Subtype.val) =
          Tree.qftpOverList (fun _ : Unit ↦ x'.val) (P.map Subtype.val) →
        Tree.qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x.val)) =
          Tree.qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x'.val)) := by
  obtain ⟨P, hP, hdef⟩ :=
    omittedTree_first_exit_mixed_definability γ β hθ hβ w hw k hk
  refine ⟨P, hP, ?_⟩
  exact Tree.qftpOverList_controls_of_mixed_definitions (omittedTreeCut γ β)
    (omittedTreeCut_root_mem γ β)
    (fun y hy i m ↦ omittedTreeCut_restrict_mem γ β y hy i m) w P hdef

end Paper
