import Paper.Tree.FirstExitTypeRecord
import Paper.Tree.CutNatEmbedding
import Paper.Tree.LengthCode
import Paper.FiniteRecordEncoding

/-!
# Finite-list codes for realized singleton types over a support cut

Source: the first-exit record and counting-record paragraphs of Lemma 4.14,
`literature/nonfree_tree_algebra_lecture.pdf`, pages 29–30. This statement isolates
existence and recovery of the record, independently of its cardinality bound.
-/

namespace Paper

universe u

/-- Singleton types over a support cut are determined by finite lists of cut nodes.
Source: Lemma 4.14, pages 29–30, especially the counting-record paragraph on page 30.
The code retains the pure-node metadata as well as the named nodes; a control list by
itself is not asserted to determine a singleton type. No strict upper bound is needed
for the record, and the beta=lambda case can simply record the node itself.

Proof: Write `J = J_gamma` and `K = J_gamma[beta]`. For inside nodes keep an inside
marker and the node itself. For outside nodes use the following source construction.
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

For counting, use the same tests with any named cut node in place of a tuple entry.
Pure tests among `w`, its restrictions and the root depend only on the length of `w`.
Indeed, genuine restrictions at distinct levels have different lengths; at one level
the three restrictions are distinct siblings in choice order. Two nonroot term values
whose lengths exceed `i` share the prefix of `w` at `i`; otherwise prefix equality
reduces to equality of the values. Root, level, initial-segment and successor tests
are decided by these same facts. Thus an inside marker and `w` determine its type
when it is inside; otherwise an outside marker, the list, length, `k` and case labels
determine every atomic answer over `K`, and Proposition 3.7 determines the full type.


Choose a surviving tag xi from {0,1}, different from gamma. Let e(n) be the shifted
scalar-only node with this tag and unshifted scalar n. All its support labels are below
beta because theta.ord <= beta, and all finite nodes lie in its summand. Thus e(n) is in
K, and the literal block shift makes e injective. For an inside node w use the list
[e(0),w]. For an outside node use [e(1),e(L),e(k),e(c0),e(c1),e(c2)] followed by its
ordered control list, where L=0 for a branch and L=length(w)+1 for a finite node, and
c0,c1,c2 are the three source case labels. (Any injective finite-length convention works;
use the same convention for every node.) Make the least-sibling and record choices once
by classical choice. Equality of two lists gives the same inside/outside marker. Inside
nodes are then equal. Outside records have the same length marker, first-exit index, case
labels and named nodes, so the preceding pure and mixed atomic checks give the same truth
value for every atom with a fixed named parameter from K. Parameter-only atoms are fixed.
Proposition 3.7 gives equality of the complete singleton types. This constructs the code
function and proves the asserted implication, without any claim that the codes are unique.
-/
theorem omittedTree_singleton_type_finite_code (γ : (Cardinals.lam.{u}).ord.ToType)
    (β : Ordinal.{u}) (hθ : (Cardinals.theta.{u}).ord ≤ β)
    (hβ : β ≤ (Cardinals.lam.{u}).ord) :
    ∃ code : (omittedStationaryTree γ).Node → List (omittedTreeCut γ β),
      ∀ w w', code w = code w' →
        Tree.qftpOver (fun _ : Unit ↦ w) (omittedTreeCut γ β) =
          Tree.qftpOver (fun _ : Unit ↦ w') (omittedTreeCut γ β) := by
  classical
  let J := omittedStationaryTree γ
  let K := omittedTreeCut γ β
  let O := {w : J.Node // w ∉ K}
  have first (w : O) := omittedTree_exists_first_exit γ β w.val w.property
  choose k hk using first
  obtain ⟨cases, params, hrec⟩ := omittedTree_first_exit_type_record γ β hθ hβ k hk
  obtain ⟨e⟩ := omittedTreeCut_nat_embedding γ β hθ
  -- Pack all five natural or finite metadata fields into one encodable item.
  let A := ℕ × ℕ × (Fin 3 × Fin 3 × Fin 3)
  obtain ⟨enc⟩ := finiteRecord_list_embedding A e
  let record (w : O) : A × List K :=
    ((w.val.val.lengthCode, k w, cases w), params w)
  let code (w : J.Node) : List K :=
    if hw : w ∈ K then [e 0, ⟨w, hw⟩] else e 1 :: enc (record ⟨w, hw⟩)
  refine ⟨code, ?_⟩
  intro w w' h
  by_cases hw : w ∈ K <;> by_cases hw' : w' ∈ K
  · simp only [code, dite_eq_left hw, dite_eq_left hw', List.cons.injEq,
      and_true] at h
    have heq : w = w' := congrArg Subtype.val h.2
    subst w'
    rfl
  · simp only [code, dite_eq_left hw, dite_eq_right hw'] at h
    exact (Nat.zero_ne_one (e.injective (List.cons.inj h).1)).elim
  · simp only [code, dite_eq_right hw, dite_eq_left hw'] at h
    exact (Nat.zero_ne_one (e.injective (List.cons.inj h).1).symm).elim
  · simp only [code, dite_eq_right hw, dite_eq_right hw'] at h
    have hr := enc.injective (List.cons.inj h).2
    have hm := (Prod.mk.inj hr).1
    have hlen := (Prod.mk.inj hm).1
    have hk' := (Prod.mk.inj (Prod.mk.inj hm).2).1
    have hc := (Prod.mk.inj (Prod.mk.inj hm).2).2
    exact hrec ⟨w, hw⟩ ⟨w', hw'⟩ (RawNode.length_eq_of_lengthCode_eq hlen)
      hk' hc (Prod.mk.inj hr).2

end Paper
