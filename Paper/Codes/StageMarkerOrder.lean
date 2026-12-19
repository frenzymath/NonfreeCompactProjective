import Paper.Codes.Stage
import Paper.Codes.Similarity
import Paper.Tree.TypeRestriction
import Mathlib.Data.Finset.Max
import Paper.Tree.TerminalSiblingOrder

/-!
# Literal stage markers recover tag equality and order

Source: Definition 7.11, pp. 49–50, and the last-stage selection in the proof
of Proposition 7.14, p. 52, of `literature/nonfree_tree_algebra_lecture.pdf`.
The marker is the length-one node with scalar `lambda * xi`.
-/

namespace Paper

universe u v w x

/-- Every literal marker has length one, including the marker of tag zero.
Source: Definition 7.11, p. 49. Its raw node is a scalar-only terminal. -/
@[simp] theorem stageCodeMarker_length (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) (ξ : H) :
    (stageCodeMarker H hH ξ).length = 1 := by
  change ((0 + 1 : ℕ) : Ordinal.{u}) = 1
  simp

/-- A literal stage marker is never the common root, including at tag zero.
Source: Definition 7.11, p. 49. Terminal and root are disjoint constructors. -/
theorem stageCodeMarker_ne_root (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) (ξ : H) :
    stageCodeMarker H hH ξ ≠ (stationaryTaggedSum H hH).root := by
  intro h
  have heq := congrArg Subtype.val h
  cases heq

/-- Equality of literal markers recovers their ordinal tags.
Source: Definition 7.11 and Proposition 7.14, pp. 49 and 52. Equality of the
terminal scalar values gives `lambda * xi = lambda * eta`; multiplication
on the left by the positive ordinal `lambda` is strictly increasing. -/
theorem stageCodeMarker_injective (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) :
    Function.Injective (stageCodeMarker H hH) := by
  intro ξ η h
  apply Subtype.ext
  have heq := congrArg (fun v : (stationaryTaggedSum H hH).Node ↦
    match v.val with
    | .terminal _ a => a.val
    | _ => 0) h
  change (Cardinals.lam.{u}).ord * ξ.val + 0 =
    (Cardinals.lam.{u}).ord * η.val + 0 at heq
  have hpos : 0 < (Cardinals.lam.{u}).ord :=
    Cardinal.ord_pos.mpr (Cardinal.succ_pos _)
  exact (Ordinal.isNormal_mul_right hpos).strictMono.injective (by simpa using heq)

/-- Sibling order of literal markers is exactly ordinal order of their tags.
Source: Definition 7.11 and the last-stage argument of Proposition 7.14,
pp. 49 and 52. The two terminal lists are empty, so sibling order compares
`lambda * xi` and `lambda * eta`; strict monotonicity reflects the comparison. -/
theorem stageCodeMarker_siblingLess_iff (H : Set (Ordinal.{u}))
    (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord) (ξ η : H) :
    (stageCodeMarker H hH ξ).SiblingLess (stageCodeMarker H hH η) ↔ ξ.val < η.val := by
  have hpos : 0 < (Cardinals.lam.{u}).ord :=
    Cardinal.ord_pos.mpr (Cardinal.succ_pos _)
  have ht := Tree.Node.siblingLess_terminal_iff
    (v := stageCodeMarker H hH ξ) (w := stageCodeMarker H hH η)
    (ts := []) (us := [])
    (a := TaggedSum.blockEmbedding (Cardinals.lam.{u}).ord H ξ ⟨0, hpos⟩)
    (b := TaggedSum.blockEmbedding (Cardinals.lam.{u}).ord H η ⟨0, hpos⟩) rfl rfl
  rw [ht]
  simp only [true_and]
  change (Cardinals.lam.{u}).ord * ξ.val + 0 <
    (Cardinals.lam.{u}).ord * η.val + 0 ↔ ξ.val < η.val
  simpa only [add_zero] using (Ordinal.isNormal_mul_right hpos).strictMono.lt_iff_lt

/-- Equal joint types of literal marker lists give the same equality and strict
order pattern of stage tags. Source: Proposition 7.14, p. 52. Test the atomic
equality and sibling-order formulas at any two slots, then reflect these tests
by marker injectivity and the preceding sibling-order equivalence. Repetitions,
empty lists, and tag zero are allowed. -/
theorem stageCodeMarker_pattern_of_qftp
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    {ι : Type v} (a b : ι → H)
    (h : Tree.qftp (fun i ↦ stageCodeMarker H hH (a i)) =
      Tree.qftp (fun i ↦ stageCodeMarker H hH (b i))) :
    (∀ i j, a i = a j ↔ b i = b j) ∧
      ∀ i j, (a i).val < (a j).val ↔ (b i).val < (b j).val := by
  let term (i : ι) : Tree.language.Term (ι ⊕ Empty) := .var (.inl i)
  constructor
  · intro i j
    let φ : Tree.QFFormula ι Empty :=
      ⟨(term i).equal (term j), (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF⟩
    have hh : φ ∈ Tree.qftp (fun i ↦ stageCodeMarker H hH (a i)) ↔
        φ ∈ Tree.qftp (fun i ↦ stageCodeMarker H hH (b i)) := by rw [h]
    change ((term i).equal (term j)).Realize
        (Sum.elim (fun i ↦ stageCodeMarker H hH (a i)) Empty.elim) ↔
      ((term i).equal (term j)).Realize
        (Sum.elim (fun i ↦ stageCodeMarker H hH (b i)) Empty.elim) at hh
    simpa only [FirstOrder.Language.Formula.realize_equal,
      FirstOrder.Language.Term.realize, term, Sum.elim_inl,
      (stageCodeMarker_injective H hH).eq_iff] using hh
  · intro i j
    let r : Tree.language.Relations 2 := .siblingLess
    let φ : Tree.QFFormula ι Empty :=
      ⟨r.formula ![term i, term j], (FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _).isQF⟩
    have hh : φ ∈ Tree.qftp (fun i ↦ stageCodeMarker H hH (a i)) ↔
        φ ∈ Tree.qftp (fun i ↦ stageCodeMarker H hH (b i)) := by rw [h]
    change (r.formula ![term i, term j]).Realize
        (Sum.elim (fun i ↦ stageCodeMarker H hH (a i)) Empty.elim) ↔
      (r.formula ![term i, term j]).Realize
        (Sum.elim (fun i ↦ stageCodeMarker H hH (b i)) Empty.elim) at hh
    rw [FirstOrder.Language.Formula.realize_rel,
      FirstOrder.Language.Formula.realize_rel] at hh
    change (stageCodeMarker H hH (a i)).SiblingLess (stageCodeMarker H hH (a j)) ↔
      (stageCodeMarker H hH (b i)).SiblingLess (stageCodeMarker H hH (b j)) at hh
    simpa only [stageCodeMarker_siblingLess_iff] using hh

/-- Corresponding finite selections of marker slots name equally many distinct
stages. Source: the induction measure in Proposition 7.14, p. 52. Induct over
the selected slots. Equality reflection says a newly selected tag has already
occurred on one side exactly when its mate has occurred on the other side, so
both distinct-tag counts increase together. The empty selection has count zero. -/
theorem stageCodeMarker_distinct_count_eq
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    {ι : Type v} (a b : ι → H)
    (h : Tree.qftp (fun i ↦ stageCodeMarker H hH (a i)) =
      Tree.qftp (fun i ↦ stageCodeMarker H hH (b i))) (slots : Finset ι) :
    (slots.image a).card = (slots.image b).card := by
  classical
  induction slots using Finset.induction_on with
  | empty => simp
  | @insert i slots hi ih =>
      have hm : a i ∈ slots.image a ↔ b i ∈ slots.image b := by
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨j, hj, heq⟩
          exact ⟨j, hj, (stageCodeMarker_pattern_of_qftp H hH a b h).1 j i |>.mp heq⟩
        · rintro ⟨j, hj, heq⟩
          exact ⟨j, hj, (stageCodeMarker_pattern_of_qftp H hH a b h).1 j i |>.mpr heq⟩
      rw [Finset.image_insert, Finset.image_insert]
      by_cases ha : a i ∈ slots.image a
      · rw [Finset.card_insert_of_mem ha, Finset.card_insert_of_mem (hm.mp ha), ih]
      · rw [Finset.card_insert_of_notMem ha,
          Finset.card_insert_of_notMem (fun hb ↦ ha (hm.mpr hb)), ih]

/-- A nonempty finite marker tuple has a slot which is maximal on both sides of
a type comparison. Source: the last-stage selection in Proposition 7.14, p. 52.
Choose a maximum of the first finite list. If another second-side tag exceeded
its mate, order reflection would contradict the first-side maximum. -/
theorem stageCodeMarker_exists_common_maximal_slot
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio (Cardinals.lam.{u}).ord)
    {ι : Type v} [Fintype ι] [Nonempty ι] (a b : ι → H)
    (h : Tree.qftp (fun i ↦ stageCodeMarker H hH (a i)) =
      Tree.qftp (fun i ↦ stageCodeMarker H hH (b i))) :
    ∃ i, (∀ j, (a j).val ≤ (a i).val) ∧ ∀ j, (b j).val ≤ (b i).val := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (a i).val)
    Finset.univ_nonempty
  refine ⟨i, fun j ↦ hi j (Finset.mem_univ j), ?_⟩
  intro j
  apply le_of_not_gt
  intro hij
  exact (not_lt_of_ge (hi j (Finset.mem_univ j)))
    ((stageCodeMarker_pattern_of_qftp H hH a b h).2 i j |>.mpr hij)

set_option backward.isDefEq.respectTransparency false in
/-- The first slot of an insertion code is exactly its marker, even with empty
old, piece, or new blocks. Source: Definition 7.11, p. 49. Evaluate the canonical
address through the displayed ordered concatenation of input blocks. -/
theorem stageCodeInsertion_marker_parameterAt
    {L : Set (Ordinal.{u})} {I : Tree L} {A : CodeAlphabet.{v}}
    {r s : ℕ} (term : BooleanTerm (Fin r ⊕ Fin s))
    (pairs : Fin s → ℕ × ℕ) (marker : I.Node)
    (old : Fin r → FiniteCode (stageCodeAlphabet A) I.Node)
    (pieces : Fin (stageCodePieces pairs).length → FiniteCode (stageCodeAlphabet A) I.Node)
    (nodes : Fin s → I.Node) :
    (Code.finite (stageCodeInsertion term pairs marker old pieces nodes)).parameterAt
      (0, false, [0]) = marker := by
  simp [Code.parameterAt, Code.shape, Code.parameterList, CodeShape.parameterAt,
    stageCodeInsertion, FiniteCode.app, FiniteCode.shape, FiniteCode.parameterList,
    FiniteCodeShape.parameterAt, FiniteCode.node, Fin.append, stageCodeAlphabet,
    StageCodeSymbol.arity, Fin.addCases]

/-- Selecting any common code addresses from similar tuples gives equal tree
types, with all repetitions retained. Source: Lemma 3.8, p. 14, used for marker
and old-input selection in Proposition 7.14, p. 52. Apply tuple-type restriction
to the joint parameter tuples. Empty and infinite address selections are allowed. -/
theorem CodeTupleSimilarFin.qftp_selected_parameters
    {L : Set (Ordinal.{u})} {I : Tree L} {A : CodeAlphabet.{v}} {n : ℕ}
    {a b : Fin n → Code A I.Node} (h : CodeTupleSimilarFin a b)
    {κ : Type w} (select : κ → Fin n × CodeShape.Address) :
    Tree.qftp (fun k ↦ (a (select k).1).parameterAt (select k).2) =
      Tree.qftp (fun k ↦ (b (select k).1).parameterAt (select k).2) := by
  exact (Tree.qftp_restrictions I).2 I Empty.elim Empty.elim _ _ select h.2

end Paper
