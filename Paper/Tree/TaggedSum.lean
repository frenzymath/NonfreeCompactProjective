import Paper.Tree.Basic
import Paper.Ordinal.BlockSeparation

/-!
# Tag recovery in the ordinal-block tagged sum

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11,
pp. 26--27.  The source trees use labels below `lambda`; the displayed tagged
nodes are represented over `Set.univ`, since all shifted first-coordinate labels
are ordinals and the set of displayed nodes itself records the ambient restriction.
-/

namespace Paper

universe u

/-- Forget the label-set proof on a scalar when viewing it in the ambient ordinal set. -/
def embedScalar {lam : Ordinal.{u}} (a : Scalar (Set.Iio lam)) : Scalar (Set.univ) :=
  ⟨a.1, Set.mem_univ _⟩

/-- Shift one scalar into the ordinal block tagged by `xi`. -/
def shiftScalar (lam xi : Ordinal.{u}) (a : Scalar (Set.Iio lam)) : Scalar (Set.univ) :=
  ⟨lam * xi + a.1, Set.mem_univ _⟩

/-- Map an increasing triple into the ambient ordinal-labelled node type. -/
def embedTriple {lam : Ordinal.{u}} (t : Triple (Set.Iio lam)) : Triple (Set.univ) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ embedScalar (t i))
    (by
      intro i j hij
      exact t.strictMono hij)

/-- Shift an increasing triple entrywise into one ordinal block. -/
def shiftTriple (lam xi : Ordinal.{u}) (t : Triple (Set.Iio lam)) : Triple (Set.univ) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ shiftScalar lam xi (t i))
    (by
      intro i j hij
      exact add_lt_add_right (show (t i).1 < (t j).1 from t.strictMono hij) _)

/-- The first-coordinate shift from Definition 4.11.

For a terminal node with no initial triples, the final scalar is in position zero
and is shifted.  For a terminal node beginning with a triple, only that first
triple is shifted; all later entries are merely viewed in the ambient label set.
For a branch, only position zero is shifted.
-/
def shiftedNode (lam xi : Ordinal.{u}) :
    RawNode (Set.Iio lam) → RawNode (Set.univ)
  | .root => .root
  | .terminal triples scalar =>
      match triples with
      | [] => .terminal [] (shiftScalar lam xi scalar)
      | t :: ts =>
          .terminal (shiftTriple lam xi t :: ts.map embedTriple) (embedScalar scalar)
  | .branch triples =>
      .branch (fun n ↦ if n = 0 then shiftTriple lam xi (triples n)
        else embedTriple (triples n))

/-- The common-root tagged union of the summand trees. -/
def taggedSum (lam : Ordinal.{u}) (H : Set (Ordinal.{u}))
    (K : Ordinal.{u} → Tree (Set.Iio lam)) : Set (RawNode (Set.univ)) :=
  {RawNode.root} ∪ {w | ∃ xi ∈ H, ∃ v : RawNode (Set.Iio lam),
    v ∈ K xi ∧ v ≠ RawNode.root ∧ shiftedNode lam xi v = w}

private lemma embedScalar_inj {lam : Ordinal.{u}}
    {a b : Scalar (Set.Iio lam)} (h : embedScalar a = embedScalar b) : a = b := by
  exact Subtype.ext (congrArg (fun z : Scalar (Set.univ) => z.1) h)

private lemma embedTriple_inj {lam : Ordinal.{u}}
    {t t' : Triple (Set.Iio lam)} (h : embedTriple t = embedTriple t') : t = t' := by
  apply DFunLike.ext t t'
  intro i
  apply embedScalar_inj
  exact congrArg (fun q : Triple (Set.univ) => q i) h

private lemma shiftScalar_recover {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    {xi xi' : Ordinal.{u}} {a a' : Scalar (Set.Iio lam)}
    (h : shiftScalar lam xi a = shiftScalar lam xi' a') :
    xi = xi' ∧ a = a' := by
  have hval : lam * xi + a.1 = lam * xi' + a'.1 :=
    congrArg Subtype.val h
  have hxi : xi = xi' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt ((ordinal_block_separation hlam).1 hlt a.property a'.property)) hval
    · exact (ne_of_lt ((ordinal_block_separation hlam).1 hgt a'.property a.property)) hval.symm
  subst xi'
  have ha : a.1 = a'.1 := by
    exact (ordinal_block_separation hlam).2 xi |>.2
      (show a.1 ∈ Set.Iio lam from a.property)
      (show a'.1 ∈ Set.Iio lam from a'.property) hval
  exact ⟨rfl, Subtype.ext ha⟩

private lemma shiftTriple_recover {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    {xi xi' : Ordinal.{u}} {t t' : Triple (Set.Iio lam)}
    (h : shiftTriple lam xi t = shiftTriple lam xi' t') :
    xi = xi' ∧ t = t' := by
  have hzero : shiftScalar lam xi (t 0) = shiftScalar lam xi' (t' 0) :=
    congrArg (fun q : Triple (Set.univ) => q 0) h
  obtain ⟨hxi, hzero⟩ := shiftScalar_recover hlam hzero
  subst xi'
  have ht : t = t' := by
    apply DFunLike.ext t t'
    intro i
    have hi : shiftScalar lam xi (t i) = shiftScalar lam xi (t' i) :=
      congrArg (fun q : Triple (Set.univ) => q i) h
    exact (shiftScalar_recover hlam hi).2
  exact ⟨rfl, ht⟩

private lemma shiftedNode_recover {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    {xi xi' : Ordinal.{u}} {v v' : RawNode (Set.Iio lam)}
    (hnv : v ≠ RawNode.root) (hnv' : v' ≠ RawNode.root)
    (heq : shiftedNode lam xi v = shiftedNode lam xi' v') :
    xi = xi' ∧ v = v' := by
  cases v with
  | root => exact False.elim (hnv rfl)
  | terminal triples scalar =>
      cases v' with
      | root => exact False.elim (hnv' rfl)
      | terminal triples' scalar' =>
          cases triples with
          | nil =>
            cases triples' with
            | nil =>
              simp only [shiftedNode] at heq
              have hs : shiftScalar lam xi scalar = shiftScalar lam xi' scalar' := by
                injection heq
              obtain ⟨hxi, hs⟩ := shiftScalar_recover hlam hs
              exact ⟨hxi, by cases hs; rfl⟩
            | cons t' ts' =>
              simp only [shiftedNode] at heq
              cases heq
          | cons t ts =>
            cases triples' with
            | nil =>
              simp only [shiftedNode] at heq
              cases heq
            | cons t' ts' =>
              simp only [shiftedNode] at heq
              have hfields := (RawNode.terminal.injEq _ _ _ _).mp heq
              have hlist := hfields.1
              have ht : shiftTriple lam xi t = shiftTriple lam xi' t' :=
                (List.cons.inj hlist).1
              have hts : List.map embedTriple ts = List.map embedTriple ts' :=
                (List.cons.inj hlist).2
              have hs : embedScalar scalar = embedScalar scalar' := hfields.2
              obtain ⟨hxi, ht⟩ := shiftTriple_recover hlam ht
              subst xi'
              have hts' : ts = ts' :=
                (List.map_injective_iff.mpr (fun a b hab ↦ embedTriple_inj hab)) hts
              have hs' : scalar = scalar' := embedScalar_inj hs
              exact ⟨rfl, by simpa [ht, hts', hs']⟩
      | branch triples' =>
          cases triples with
          | nil =>
            simp only [shiftedNode] at heq
            cases heq
          | cons t ts =>
            simp only [shiftedNode] at heq
            cases heq
  | branch triples =>
      cases v' with
      | root => exact False.elim (hnv' rfl)
      | terminal triples' scalar' =>
          cases triples' with
          | nil =>
            simp only [shiftedNode] at heq
            cases heq
          | cons t' ts' =>
            simp only [shiftedNode] at heq
            cases heq
      | branch triples' =>
          simp only [shiftedNode] at heq
          have hfun := (RawNode.branch.injEq _ _).mp heq
          have hzero : shiftTriple lam xi (triples 0) =
              shiftTriple lam xi' (triples' 0) := by
            simpa using congrFun hfun 0
          obtain ⟨hxi, ht0⟩ := shiftTriple_recover hlam hzero
          subst xi'
          have htriples : triples = triples' := by
            funext n
            by_cases hn : n = 0
            · subst n
              exact ht0
            · have hn' := congrFun hfun n
              have hemb : embedTriple (triples n) = embedTriple (triples' n) := by
                simpa [hn] using hn'
              exact embedTriple_inj hemb
          exact ⟨rfl, congrArg RawNode.branch htriples⟩

/--
Unique recovery of the tag and unshifted node in the ordinal-block tagged sum.

Source: the block-recovery sentence immediately following Definition 4.11,
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 26--27.

Proof: Equality of two displayed nonroot nodes forces equality of their lengths
and of the first-coordinate shape.  Choosing one first-coordinate ordinal gives
`lambda * xi + a` and `lambda * xi' + a'`, with both offsets below `lambda`.
Strict separation of distinct ordinal blocks rules out either strict tag
inequality, so the tags agree.  For the common tag, strict increase of the block
map gives equality of the unshifted first coordinate; all later coordinates were
left unchanged, hence the source raw nodes agree.  A displayed nonroot element
has existence by the defining tagged-union comprehension, and the preceding
argument gives uniqueness of its pair.  The root is deliberately excluded,
although it is the common element of every summand.
-/
theorem tag_recovery {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam)
    (K : Ordinal.{u} → Tree (Set.Iio lam))
    {xi xi' : Ordinal.{u}} {v v' : RawNode (Set.Iio lam)}
    (hxi : xi ∈ H) (hxi' : xi' ∈ H)
    (hv : v ∈ K xi) (hv' : v' ∈ K xi')
    (hnv : v ≠ RawNode.root) (hnv' : v' ≠ RawNode.root)
    (heq : shiftedNode lam xi v = shiftedNode lam xi' v') :
    xi = xi' ∧ v = v' := by
  exact shiftedNode_recover hlam hnv hnv' heq

/-- Every nonroot element of the tagged union has exactly one displayed pair. -/
theorem taggedSum_unique_pair {lam : Ordinal.{u}} (hlam : lam ≠ 0)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam)
    (K : Ordinal.{u} → Tree (Set.Iio lam)) {w : RawNode (Set.univ)}
    (hw : w ∈ taggedSum lam H K) (hnw : w ≠ RawNode.root) :
    ∃ xi ∈ H, ∃ v : RawNode (Set.Iio lam),
      v ∈ K xi ∧ v ≠ RawNode.root ∧ shiftedNode lam xi v = w ∧
      ∀ xi' ∈ H, ∀ v' : RawNode (Set.Iio lam),
        v' ∈ K xi' → v' ≠ RawNode.root → shiftedNode lam xi' v' = w →
          xi' = xi ∧ v' = v := by
  rcases hw with hw | hw
  · exact False.elim (hnw hw)
  · obtain ⟨xi, hxi, v, hv, hnv, heq⟩ := hw
    refine ⟨xi, hxi, v, hv, hnv, heq, ?_⟩
    intro xi' hxi' v' hv' hnv' heq'
    exact tag_recovery hlam H hH K hxi' hxi hv' hv hnv' hnv (heq'.trans heq.symm)

end Paper
