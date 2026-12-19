import Paper.Tree.FiniteControlInside
import Paper.Tree.FiniteControlOutside
import Paper.Tree.FiniteTypeCoding
import Paper.Tree.SupportCutCardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Finite control of comparisons with a support cut

Source: Lemma 4.14, pages 29–30 of `literature/nonfree_tree_algebra_lecture.pdf`.
The ambient tree is the literal omitted stationary sum of Definition 4.11. Both types
in the finite-control implication are evaluated in that ambient tree. A list of cut nodes
retains its order and repeated entries under the inclusion into the ambient node type.
-/

namespace Paper

universe u v

/-- Finite control of comparisons and the bound on realized one-node types over a cut.
Source: Lemma 4.14, pages 29–30 of `literature/nonfree_tree_algebra_lecture.pdf`.

The first component supplies one finite list for each `w`, before the ordinal length and
the two tuples are chosen. The subtype `K` ensures that every list entry and tuple entry
belongs to the cut. The joint tuple uses names `Unit ⊕ ρ.ToType`: the unique left name is
the first entry `w`, and the right names are the ordered entries of the original tuple.
The second component counts the range of the singleton-type map, hence only realized
types, and requires the strict upper bound on `β`. Nodes are represented using ordinals
in `Type (u + 1)`, so the cardinal bound uses the lift of the paper's `theta`.

Proof: Write `J = J_gamma` and `K = J_gamma[beta]`. The root is in `K`, and every
restriction of a cut node remains in the cut: its tag and unshifted labels are among
those of the original node. Thus every term on cut nodes and named cut parameters has
value in `K`. If `w` is in `K`, take the one-entry list `[w]`. Replacing the first slot
of any joint formula by this parameter name makes it a formula over that list, so the
desired implication follows. This includes the root and the case `beta = lambda`.

Suppose `w` is outside `K`. By restriction composition, every term on `w` has value `w`
or one restriction of `w`, and restrictions fix the root. There is a least natural level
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

Fix any ordinal and two cut tuples with equal types over the constructed list. Tests
on `w` and the root have fixed answers. Tests on cut terms alone already agree by
the hypothesis. Every remaining atom has one term of each kind, since an atom has at
most two terms and each term has at most one starting name. The preceding descriptions
express its answer by quantifier-free tests on the cut tuple and the named list, with
constants fixed by `w`; those answers agree as well. Proposition 3.7 then gives equal
joint quantifier-free types. No bound on the ordinal or the tuple length is used.

For counting, use the same tests with any named cut node in place of a tuple entry.
Pure tests among `w`, its restrictions and the root depend only on the length of `w`.
Indeed, genuine restrictions at distinct levels have different lengths; at one level
the three restrictions are distinct siblings in choice order. Two nonroot term values
whose lengths exceed `i` share the prefix of `w` at `i`; otherwise prefix equality
reduces to equality of the values. Root, level, initial-segment and successor tests
are decided by these same facts. Thus an inside marker and `w` determine its type
when it is inside; otherwise an outside marker, the list, length, `k` and case labels
determine every atomic answer over `K`, and Proposition 3.7 determines the full type.

When `beta < lambda`, the cut-cardinality lemma gives `|K| = theta`. Encode the
countable metadata into finite lists from `K` as follows. In a fixed surviving block
tagged by zero or one, let `e(n)` be the length-one node with unshifted scalar `n`.
All these nodes are in `K`, and `e` is injective. Encode an inside record by
`[e(0),w]`, and an outside record by `[e(1),e(L),e(k),e(c_0),e(c_1),e(c_2)]`
followed by its list. Here `L = 0` for a branch and `L = n + 1` for finite length
`n`; each case label is in `{0,1,2}`. Equality of encodings forces the same marker,
metadata and list, so forces equal types. For each used encoding choose a realizing
node; for unused lists choose the root. The map sending a list to its chosen node's
type has as range exactly all realized singleton types. `Cardinal.mk_list_eq_mk`
and `Cardinal.mk_range_le` give the bound `theta`, transported to the representation's
universe by cardinal lift. The first assertion did not use the strict upper bound.
-/
theorem omittedTree_finite_control (γ : (Cardinals.lam.{u}).ord.ToType)
    (β : Ordinal.{u}) (hθ : (Cardinals.theta.{u}).ord ≤ β)
    (hβ : β ≤ (Cardinals.lam.{u}).ord) :
    let J := omittedStationaryTree γ
    let K : Set J.Node := omittedTreeCut γ β
    (∀ w : J.Node, ∃ P : List K,
      ∀ (ρ : Ordinal.{v}) (a a' : ρ.ToType → K),
        Tree.qftpOverList (fun i ↦ (a i).val) (P.map (fun p ↦ p.val)) =
          Tree.qftpOverList (fun i ↦ (a' i).val) (P.map (fun p ↦ p.val)) →
        Tree.qftp (Sum.elim (fun _ : Unit ↦ w) (fun i ↦ (a i).val)) =
          Tree.qftp (Sum.elim (fun _ : Unit ↦ w) (fun i ↦ (a' i).val))) ∧
    (β < (Cardinals.lam.{u}).ord →
      Cardinal.mk (Set.range (fun w : J.Node ↦ Tree.qftpOver (fun _ : Unit ↦ w) K)) ≤
        Cardinal.lift.{u + 1} (Cardinals.theta.{u})) := by
  classical
  dsimp only
  let J := omittedStationaryTree γ
  let K : Set J.Node := omittedTreeCut γ β
  constructor
  · intro w
    by_cases hw : w ∈ K
    · refine ⟨[⟨w, hw⟩], ?_⟩
      intro ρ a a' h
      exact Tree.qftpOverList_singleton_controls w (fun i ↦ (a i).val)
        (fun i ↦ (a' i).val) (by simpa only [List.map_singleton] using h)
    · exact omittedTree_outside_finite_control γ β hθ hβ w hw
  · intro hproper
    have hK : Cardinal.mk K = Cardinal.lift.{u + 1, u} Cardinals.theta.{u} :=
      omittedTreeCut_cardinal γ β hθ hproper
    have hθinf : Cardinal.aleph0 ≤ Cardinals.theta.{u} :=
      Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le
    let : Infinite K := Cardinal.aleph0_le_mk_iff.mp (by
      rw [hK]
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_le.{u + 1, u}.mpr hθinf)
    obtain ⟨code, hcode⟩ := omittedTree_singleton_type_finite_code γ β hθ hβ
    let typ := fun w : J.Node ↦ Tree.qftpOver (fun _ : Unit ↦ w) K
    let chooseNode : List K → J.Node := fun xs ↦
      if hx : ∃ w, code w = xs then Classical.choose hx else J.root
    have hchoose (w : J.Node) : typ (chooseNode (code w)) = typ w := by
      have hx : ∃ w', code w' = code w := ⟨w, rfl⟩
      dsimp only [chooseNode]
      rw [dite_eq_left hx]
      exact hcode _ _ (Classical.choose_spec hx)
    have hrange : Set.range typ = Set.range (typ ∘ chooseNode) := by
      ext t
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨code w, hchoose w⟩
      · rintro ⟨xs, rfl⟩
        exact ⟨chooseNode xs, rfl⟩
    change Cardinal.mk (Set.range typ) ≤ Cardinal.lift.{u + 1} Cardinals.theta.{u}
    calc
      Cardinal.mk (Set.range typ) = Cardinal.mk (Set.range (typ ∘ chooseNode)) := by
        rw [hrange]
      _ ≤ Cardinal.mk (List K) := Cardinal.mk_range_le
      _ = Cardinal.mk K := Cardinal.mk_list_eq_mk K
      _ = Cardinal.lift.{u + 1} Cardinals.theta.{u} := hK

end Paper
