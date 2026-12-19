import Paper.Tree.TaggedSumData
import Paper.Tree.ShiftedNodeValidity
import Paper.Tree.ShiftRestriction
import Paper.Tree.TaggedTreeClosure
import Paper.Ordinal.BlockSeparation

/-!
# Validity of the ordinal-block tagged sum

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11 and the verification
following it, pages 26–27. The explicit data live in `Paper.Tree.TaggedSumData`. This theorem
records the length, unique nonroot representation, restriction-commutation and tree-closure
properties needed to package the sum and define its support.
-/

namespace Paper.TaggedSum

universe u


private lemma block_pair_eq {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    (H : Set (Ordinal.{u})) {xi xi' : H}
    {a a' : Scalar (Set.Iio lam)}
    (heq : blockEmbedding lam H xi a = blockEmbedding lam H xi' a') :
    xi = xi' ∧ a = a' := by
  have hval : lam * xi.val + a.val = lam * xi'.val + a'.val :=
    congrArg Subtype.val heq
  have hxiVal : xi.val = xi'.val := by
    rcases lt_trichotomy xi.val xi'.val with h | h | h
    · have hlt := (ordinal_block_separation hlam).1 h a.property a'.property
      exact False.elim ((ne_of_lt hlt) hval)
    · exact h
    · have hlt := (ordinal_block_separation hlam).1 h a'.property a.property
      exact False.elim ((ne_of_lt hlt) hval.symm)
  have hxi : xi = xi' := Subtype.ext hxiVal
  refine ⟨hxi, ?_⟩
  apply (blockEmbedding lam H xi).injective
  rw [← hxi] at heq
  exact heq

private lemma triple_pair_eq {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    (H : Set (Ordinal.{u})) {xi xi' : H}
    {t t' : Triple (Set.Iio lam)}
    (heq : t.trans (blockEmbedding lam H xi) =
      t'.trans (blockEmbedding lam H xi')) :
    xi = xi' ∧ t = t' := by
  have hzero : blockEmbedding lam H xi (t 0) =
      blockEmbedding lam H xi' (t' 0) := congrArg (fun e => e 0) heq
  obtain ⟨hxi, _⟩ := block_pair_eq hlam H hzero
  refine ⟨hxi, ?_⟩
  apply RelEmbedding.ext
  intro j
  have hj : blockEmbedding lam H xi (t j) =
      blockEmbedding lam H xi' (t' j) := congrArg (fun e => e j) heq
  rw [← hxi] at hj
  exact (blockEmbedding lam H xi).injective hj

private lemma included_triple_injective {lam : Ordinal.{u}} (H : Set (Ordinal.{u})) :
    Function.Injective (fun t : Triple (Set.Iio lam) => t.trans (inclusion lam H)) := by
  intro t t' h
  apply RelEmbedding.ext
  intro j
  exact (inclusion lam H).injective (congrArg (fun e => e j) h)

private lemma shift_pair_injective {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    (H : Set (Ordinal.{u})) {xi xi' : H}
    {v v' : RawNode (Set.Iio lam)}
    (hnv : v ≠ .root) (hnv' : v' ≠ .root)
    (heq : shift lam H xi v = shift lam H xi' v') : xi = xi' ∧ v = v' := by
  cases v with
  | root => contradiction
  | terminal ts a =>
    cases v' with
    | root => contradiction
    | terminal ts' a' =>
      cases ts with
      | nil =>
        cases ts' with
        | nil =>
          simp only [shift, RawNode.terminal.injEq] at heq
          obtain ⟨hxi, ha⟩ := block_pair_eq hlam H heq.2
          exact ⟨hxi, by simp [ha]⟩
        | cons t' ts' =>
          simp only [shift] at heq
          cases heq
      | cons t ts =>
        cases ts' with
        | nil =>
          simp only [shift] at heq
          cases heq
        | cons t' ts' =>
          simp only [shift, RawNode.terminal.injEq] at heq
          have hhead : t.trans (blockEmbedding lam H xi) =
              t'.trans (blockEmbedding lam H xi') := (List.cons.inj heq.1).1
          have htailMap : List.map (fun s => s.trans (inclusion lam H)) ts =
              List.map (fun s => s.trans (inclusion lam H)) ts' := (List.cons.inj heq.1).2
          obtain ⟨hxi, ht⟩ := triple_pair_eq hlam H hhead
          have hts : ts = ts' :=
            (List.map_injective_iff.mpr (included_triple_injective H)) htailMap
          have ha : a = a' := (inclusion lam H).injective heq.2
          exact ⟨hxi, by simp [ht, hts, ha]⟩
    | branch f =>
      cases ts with
      | nil =>
          simp only [shift] at heq
          cases heq
      | cons t ts =>
          simp only [shift] at heq
          cases heq
  | branch f =>
    cases v' with
    | root => contradiction
    | terminal ts' a' =>
      cases ts' with
      | nil =>
          simp only [shift] at heq
          cases heq
      | cons t' ts' =>
          simp only [shift] at heq
          cases heq
    | branch g =>
      simp only [shift] at heq
      have hfun : (fun i => if i = 0 then (f i).trans (blockEmbedding lam H xi)
          else (f i).trans (inclusion lam H)) =
          (fun i => if i = 0 then (g i).trans (blockEmbedding lam H xi')
          else (g i).trans (inclusion lam H)) :=
        (RawNode.branch.injEq _ _).mp heq
      have hzero : (f 0).trans (blockEmbedding lam H xi) =
          (g 0).trans (blockEmbedding lam H xi') := by
        simpa using congrFun hfun 0
      obtain ⟨hxi, ht0⟩ := triple_pair_eq hlam H hzero
      refine ⟨hxi, ?_⟩
      apply (RawNode.branch.injEq f g).mpr
      funext n
      cases n with
      | zero => exact ht0
      | succ n =>
          apply RelEmbedding.ext
          intro j
          apply (inclusion lam H).injective
          have hn : (f (n + 1)).trans (inclusion lam H) =
              (g (n + 1)).trans (inclusion lam H) := by
            simpa using congrFun hfun (n + 1)
          exact congrArg (fun e => e j) hn

/-- The first-coordinate ordinal-block construction of Definition 4.11, pages 26–27,
produces valid nodes of the same length, uniquely tagged away from the root, commutes with
every total restriction, and has a root-containing, restriction-closed carrier.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, page 26, and the
first two verification paragraphs on page 27.

Proof: The shift fixes the root. On a scalar-only terminal it translates the scalar. On a
terminal beginning with a triple it translates that triple entrywise and transports all later
triples and the terminal scalar without changing their ordinal values. On a branch it translates
only the triple at position zero. The new scalar labels belong to `labels lam H` by definition;
strict increase of `a ↦ lam * xi + a` preserves each first triple's order. These are actual
`RawNode` values, and the number of triples, terminal/branch form, and hence length are unchanged.

For unique representation, any displayed nonroot node has a first scalar or first triple.
Compare the scalar, or the first entry of that triple, in two representations. If their tags
were distinct, `ordinal_block_separation` would strictly order these entries, contradicting their
equality. Equal tags allow cancellation of the fixed left summand in ordinal addition, giving
equal unshifted first entries (all three for a triple). Later entries were unchanged, so the
whole unshifted nodes agree. Existence is the carrier's displayed comprehension. Tags are
members of the subtype `H`; proof irrelevance identifies their membership witnesses. The root
is excluded because it deliberately belongs to every summand.

For commutation, the root is immediate. At level zero a first triple is replaced on either
side by the same shifted scalar; a scalar-only node is fixed by restriction. At a positive
level, a restriction at an existing triple retains the shifted first triple, takes the same
prefix of later triples, and ends at the same original scalar. A scalar or absent position
fixes the node on both sides. This also covers branches, whose restrictions are terminal nodes.

Finally the root is in the carrier explicitly and restricts to itself. For a shifted member
`shift lam H xi v`, summand closure gives `v.restrict i m ∈ K xi`; commutation identifies its
shift with the restriction of the displayed member. If the source restriction is the root,
the result is the common root; otherwise it is again a displayed nonroot member of the same
summand. Thus the carrier satisfies exactly the two fields required of a `Tree`.
-/
theorem construction_validity (lam : Ordinal.{u}) (hlam : 0 < lam)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam) (K : H → Tree (Set.Iio lam)) :
    (∀ (xi : H) (v : RawNode (Set.Iio lam)), v ∈ K xi →
      (shift lam H xi v).length = v.length) ∧
    (∀ w ∈ carrier lam H K, w ≠ .root →
      ∃! p : H × RawNode (Set.Iio lam),
        p.2 ∈ K p.1 ∧ p.2 ≠ .root ∧ shift lam H p.1 p.2 = w) ∧
    (∀ (xi : H) (v : RawNode (Set.Iio lam)), v ∈ K xi →
      ∀ (i : ℕ) (m : Fin 3),
        (shift lam H xi v).restrict i m = shift lam H xi (v.restrict i m)) ∧
    ((RawNode.root : RawNode (labels lam H)) ∈ carrier lam H K ∧
      ∀ ⦃w : RawNode (labels lam H)⦄, w ∈ carrier lam H K →
        ∀ (i : ℕ) (m : Fin 3), w.restrict i m ∈ carrier lam H K) := by
  classical
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hlength : ∀ (xi : H) (v : RawNode (Set.Iio lam)), v ∈ K xi →
      (shift lam H xi v).length = v.length := by
    intro xi v hv
    exact shifted_node_validity hne H hH K xi v hv
  have hunique : ∀ w ∈ carrier lam H K, w ≠ .root →
      ∃! p : H × RawNode (Set.Iio lam),
        p.2 ∈ K p.1 ∧ p.2 ≠ .root ∧ shift lam H p.1 p.2 = w := by
    intro w hw hnw
    rcases hw with rfl | ⟨xi, v, hv, hnv, rfl⟩
    · exact False.elim (hnw rfl)
    · refine ⟨⟨xi, v⟩, ⟨hv, hnv, rfl⟩, ?_⟩
      intro p hp
      rcases p with ⟨xi', v'⟩
      rcases hp with ⟨hv', hnv', heq⟩
      obtain ⟨hxi, hvv⟩ := shift_pair_injective hne H hnv' hnv heq
      exact Prod.ext hxi hvv
  have hcomm : ∀ (xi : H) (v : RawNode (Set.Iio lam)), v ∈ K xi →
      ∀ (i : ℕ) (m : Fin 3),
        (shift lam H xi v).restrict i m = shift lam H xi (v.restrict i m) := by
    intro xi v hv i m
    exact restrict_shift lam H xi v i m
  exact ⟨hlength, hunique, hcomm, tagged_tree_closure lam H hH K⟩

end Paper.TaggedSum
