import Paper.Tree.FirstExitPrefixWitness
import Paper.Tree.FirstExitPrimitiveDefinitions

/-!
# Prefix and sibling definitions from first-exit names

Source: the record and mixed atomic checks of Lemma 4.14, pp. 29–30, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper

universe u

/-- The first-exit list names all inside restrictions through the exit level
and defines prefix equality and the two sibling comparisons.
Source: Lemma 4.14, pp. 29–30, “The record at the first exit” and
“What the tests can see”.

Proof: put `K = J_gamma[beta]` and `r_m = Res_k^m(w)`. Every position below
`k` is a triple, since otherwise that restriction fixes the outside node `w`.
List the `3k` earlier restrictions in order of level and choice. Each is in K.
Choose in K a node `q` of length `k+1` and prefix `w` truncated at `k`.
For `k>0` the earlier restrictions contain the tag and all unshifted labels of
that prefix, which are therefore below beta. Append scalar zero in the same
summand; every finite node belongs to its stationary summand and zero is below
beta. For `k=0` use the scalar-zero node in a retained block with tag in
`{0,1}` different from gamma; its support is below theta and hence beta.
Append q. For each m, append r_m if it is in K. If r_m is outside and has a
larger cut sibling, append the least such sibling d_m. Otherwise append nothing.
The sibling fibre is well-ordered by its final ordinal, also across the blocks
at level zero, so this minimum exists. There are at most `3k+4` names. In
particular every inside restriction through level k is named.

If w has a triple at k, no cut node has its prefix of length k+1: any such node
has the same tag and every unshifted label in each r_m, including an r_m outside
the cut. All later genuine restrictions retain this excluded prefix. If w has
a scalar at k, it is its final scalar, all r_m equal w, and later restrictions
fix w. Consequently each normalized inside value s is named. Its equality to
a varying cut node is equality to this name; for an outside s equality is false.

For prefix equality at zero use truth. For positive i with length(s) at most i,
prefix equality reduces to equality of nodes: a longer node has a triple at
the final scalar position of s. If length(s)>i, its prefix is that of w. At
i<k use the atomic formula Eq_i(y,Res_i^0(w)); at i=k use Eq_k(y,q). At i>k
the test is false: a short y has wrong length or ends in a scalar, while a
longer matching y would have the excluded prefix. These are quantifier-free
formulas using precisely the displayed list names.

For sibling comparisons an infinite s has neither orientation. A finite s of
length i+1 can compare only within its fibre of matching length and prefix.
For i<k it is named, so use the two atomic sibling comparisons with its name.
For i>k the prefix is excluded, so both tests are false. At i=k test the fibre
by the conjunction Lev_(k+1)(y) and Eq_k(y,q). There s equals some r_m. If r_m
is named use the named comparisons. Otherwise equality to y is impossible. If
d_m exists, within the fibre y<r_m iff y<d_m, and r_m<y iff y=d_m or d_m<y:
leastness leaves no cut sibling strictly between r_m and d_m. Without d_m
every cut sibling is below r_m. Conjoin these tests with the fibre guard.
All the formulas are atomic tests or finite Boolean combinations and therefore
quantifier-free. At a scalar exit the three r_m coincide; retaining repeated
names makes the same construction apply without a distinctness assumption. -/
theorem omittedTree_first_exit_prefix_sibling_definitions
    (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u})
    (hθ : (Cardinals.theta.{u}).ord ≤ β) (hβ : β ≤ (Cardinals.lam.{u}).ord)
    (w : (omittedStationaryTree γ).Node) (hw : w ∉ omittedTreeCut γ β)
    (k : ℕ) (hk : (∃ m : Fin 3, w.restrict k m ∉ omittedTreeCut γ β) ∧
      ∀ i < k, ∀ m : Fin 3, w.restrict i m ∈ omittedTreeCut γ β) :
    ∃ P : List (omittedTreeCut γ β), P.length ≤ 3 * k + 4 ∧
      (∀ i ≤ k, ∀ m : Fin 3, w.restrict i m ∈ omittedTreeCut γ β →
        w.restrict i m ∈ P.map Subtype.val) ∧
      ∀ s : (omittedStationaryTree γ).Node,
        (s = w ∨ ∃ i m, s = w.restrict i m) →
        (∀ i, ∃ F : Tree.QFFormula Unit (Fin (P.map Subtype.val).length),
          ∀ y : omittedTreeCut γ β, s.EqualPrefix i y.val ↔
            F.val.Realize
              (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
        (∃ F G : Tree.QFFormula Unit (Fin (P.map Subtype.val).length),
          ∀ y : omittedTreeCut γ β,
            (s.SiblingLess y.val ↔ F.val.Realize
              (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
            (y.val.SiblingLess s ↔ G.val.Realize
              (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get))) := by
  obtain ⟨q, hq, hqp⟩ :=
    omittedTree_first_exit_prefix_witness γ β hθ w hw k hk.2
  exact Tree.firstExit_prefix_sibling_definitions (omittedTreeCut γ β)
    (omittedTreeCut_root_mem γ β) (omittedTreeCut_restrict_mem γ β) w hw k hk q hq hqp

end Paper
