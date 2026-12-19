import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.BooleanSubalgebra
import Paper.BooleanAlgebra.CCC
import Paper.BooleanAlgebra.CompletionData
import Paper.BooleanAlgebra.CompletionTheorem
import Paper.BooleanAlgebra.CompletionInterval
import Paper.BooleanAlgebra.Coproduct
import Paper.BooleanAlgebra.Interval
import Paper.BooleanAlgebra.Knaster
import Paper.BooleanAlgebra.OrderDensity

/-!
# Insertion below an element

This file records the data and the concrete carrier used by Definition 7.1 of
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 42--43.  The choices made in
that definition (the maximal disjoint family, the coproduct, and its completion)
are explicit fields or named choice constructions. The coproduct and completion
choices use the shared existence theorems of Definitions 2.16 and Proposition 6.5;
existence of the maximal family is a separate assertion about the input data.
-/

universe u

namespace Paper

/-- A two-factor family for the coproduct used by one insertion.

The first factor is the relative interval below `u`; the second is the inserted
algebra.  Both factors have the same universe, as do the two algebras in the
insertion data.  This is only a universe presentation of the binary coproduct,
not an extra mathematical restriction on the construction.
-/
abbrev insertionFactor (C G : Type u) [CompleteBooleanAlgebra C]
    [BooleanAlgebra G] (u : C) : Bool → Type u
  | false => BooleanInterval u
  | true => G

/-- The two Boolean structures in Definition 7.1, inherited from its factors. -/
instance insertionFactorBooleanAlgebra (C G : Type u) [CompleteBooleanAlgebra C]
    [BooleanAlgebra G] (u : C) : ∀ i, BooleanAlgebra (insertionFactor C G u i) := by
  intro i
  cases i <;> infer_instance

/-- Parameters and the chosen family in Definition 7.1.

`pieces` is indexed by an arbitrary subset of `ℕ`, allowing finite families as
well as countably infinite ones.  `pieces_maximal` is the maximality condition
used in the paper: every positive old dense element below `u` meets one chosen
piece.  The old density, ccc, Knaster, and generation fields spell out the
hypotheses of the definition using the project predicates.
-/
structure BooleanInsertionParameters (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] where
  /-- The old dense Boolean subalgebra `A ⊆ C`. -/
  oldDense : BooleanSubalgebra C
  /-- Density of `A` in `C`. -/
  oldDense_dense : IsOrderDense (oldDense : Set C)
  /-- The countable chain condition on the old complete algebra. -/
  ccc : Paper.BooleanAlgebra.IsCCC C
  /-- Nontriviality of the inserted algebra. -/
  nontrivial : Nontrivial G
  /-- The Knaster property of the inserted algebra. -/
  knaster : Paper.IsKnaster G
  /-- The specified generating set `X` of `G`. -/
  generators : Set G
  /-- The specified set generates `G` as a Boolean subalgebra. -/
  generators_generate : BooleanSubalgebra.closure generators = ⊤
  /-- The element below which the insertion is made. -/
  element : C
  /-- The labels of the chosen disjoint family, a subset of `ℕ`. -/
  labels : Set ℕ
  /-- The chosen old pieces, indexed by the labels. -/
  pieces : labels → C
  /-- Every chosen piece lies in the old dense subalgebra. -/
  pieces_mem : ∀ n, pieces n ∈ oldDense
  /-- Every chosen piece is positive. -/
  pieces_positive : ∀ n, ⊥ < pieces n
  /-- Every chosen piece lies below the insertion element. -/
  pieces_le : ∀ n, pieces n ≤ element
  /-- Distinct chosen pieces are disjoint. -/
  pieces_disjoint : Pairwise (fun m n : labels ↦ Disjoint (pieces m) (pieces n))
  /-- Maximality among positive old dense elements below `element`. -/
  pieces_maximal : ∀ a ∈ oldDense, ⊥ < a → a ≤ element → ∃ n, ¬Disjoint (pieces n) a

/-- The output of one insertion.

The output carrier carries its complete Boolean algebra structure and its new
Boolean subalgebra.  `old` is the old-stage map and `inserted` is the map naming
the inserted factor. The old map preserves the finite Boolean operations; its
injectivity and preservation of arbitrary joins are the content of Proposition 7.3. The
present structure records the data of the definition itself, including the
identity old map in the zero branch.
-/
structure BooleanInsertion (C G : Type u) [BooleanAlgebra C] where
  /-- The carrier of `C⁺`. -/
  Carrier : Type u
  /-- The complete Boolean algebra structure on `Carrier`. -/
  [completeBooleanAlgebra : CompleteBooleanAlgebra Carrier]
  /-- The designated dense Boolean subalgebra `A⁺`. -/
  dense : BooleanSubalgebra Carrier
  /-- The old-stage map `C → C⁺`. -/
  old : BoundedLatticeHom C Carrier
  /-- The map naming the inserted factor `G → C⁺`. -/
  inserted : G → Carrier

attribute [instance] BooleanInsertion.completeBooleanAlgebra

/-- The chosen coproduct of the old interval and the inserted algebra. -/
noncomputable def insertionCoproduct (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] (u : C) :
    BooleanCoproductData (insertionFactor C G u) :=
  booleanCoproduct (insertionFactor C G u)

/-- The completion in Definition 7.1, chosen using Proposition 6.5. -/
noncomputable def insertionCompletion (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] (u : C) :
    BooleanCompletionData.{u, u} (insertionCoproduct C G u).Carrier :=
  Classical.choice
    (booleanCompletion_exists_unique.{u, u, u} (insertionCoproduct C G u).Carrier).1

/-- The positive-branch carrier in formula (2) of Definition 7.1. -/
abbrev positiveInsertionCarrier (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] (u : C) :=
  BooleanInterval uᶜ × (insertionCompletion C G u).Carrier

/-- Coordinatewise completeness of formula (2) in Definition 7.1. -/
noncomputable instance positiveInsertionCompleteBooleanAlgebra (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] (u : C) :
    CompleteBooleanAlgebra (positiveInsertionCarrier C G u) := by
  letI : CompleteBooleanAlgebra (insertionCompletion C G u).Carrier :=
    (insertionCompletion C G u).completeBooleanAlgebra
  infer_instance

/-- The old map in the positive branch, using the old factor of the coproduct.

Its first coordinate is `c ∧ ¬u`; its second coordinate is the completion image
of the old factor element `c ∧ u`. -/
noncomputable def positiveInsertionOld (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] (u c : C) :
    positiveInsertionCarrier C G u := by
  let K := insertionCoproduct C G u
  let j := insertionCompletion C G u
  let left : BooleanInterval u := ⟨c ⊓ u, inf_le_right⟩
  exact (⟨c ⊓ uᶜ, inf_le_right⟩,
    j.embedding (K.inclusion false left))

/-- The old map of Definition 7.1 preserves the finite Boolean operations.
The restrictions to the two old intervals preserve meets and joins by
distributivity; the factor map and completion map preserve these operations.
The restriction units are `uᶜ` and `u`, so the product map is unital. -/
noncomputable def positiveInsertionOldHom (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] (u : C) :
    BoundedLatticeHom C (positiveInsertionCarrier C G u) := by
  let cut (b : C) : BoundedLatticeHom C (BooleanInterval b) :=
    { toFun := fun a ↦ ⟨a ⊓ b, inf_le_right⟩
      map_sup' := fun a c ↦ Subtype.ext (inf_sup_right a c b)
      map_inf' := fun a c ↦ Subtype.ext (by
        change (a ⊓ c) ⊓ b = (a ⊓ b) ⊓ (c ⊓ b)
        simp only [inf_assoc, inf_left_comm, inf_idem])
      map_top' := Subtype.ext (top_inf_eq b)
      map_bot' := Subtype.ext (bot_inf_eq b) }
  let right := (insertionCompletion C G u).embedding.comp
    (((insertionCoproduct C G u).inclusion false).comp (cut u))
  exact
    { toFun := positiveInsertionOld C G u
      map_sup' := fun a b ↦ Prod.ext (map_sup (cut uᶜ) a b) (map_sup right a b)
      map_inf' := fun a b ↦ Prod.ext (map_inf (cut uᶜ) a b) (map_inf right a b)
      map_top' := Prod.ext (map_top (cut uᶜ)) (map_top right)
      map_bot' := Prod.ext (map_bot (cut uᶜ)) (map_bot right) }

/-- The inserted factor map in the positive branch.

Its first coordinate is zero and its second coordinate is the completion image
of the right factor element.  The unit of the image is the element `u` in the
second coordinate, as required by the relative interval convention. -/
noncomputable def positiveInsertionInserted (C G : Type u)
    [CompleteBooleanAlgebra C] [BooleanAlgebra G] (u : C) (g : G) :
    positiveInsertionCarrier C G u := by
  let K := insertionCoproduct C G u
  let j := insertionCompletion C G u
  exact (⊥, j.embedding (K.inclusion true g))

/-- One insertion of `G` below `u`, Definition 7.1.

If `u = 0`, the output is `(A,C)` with identity old map, and the inserted map
is the constant bottom map because no copy is inserted.  If `u ≠ 0`, the output
carrier is

`(C ↾ ¬u) × completion ((C ↾ u) * G)`.

The dense subalgebra is generated by the old image and the local elements
`a_n ∧ x` for `n` in the chosen maximal family and `x` in the specified
generating set.  The existence and properties of the family are hypotheses of
`BooleanInsertionParameters`; they are proved separately in the insertion-chain
development, as in the paper.
-/
noncomputable def booleanInsertion {C G : Type u}
    [CompleteBooleanAlgebra C] [BooleanAlgebra G]
    (p : BooleanInsertionParameters C G) : BooleanInsertion C G := by
  classical
  by_cases hu : p.element = ⊥
  · exact
      { Carrier := C
        completeBooleanAlgebra := inferInstance
        dense := p.oldDense
        old := BoundedLatticeHom.id C
        inserted := fun _ ↦ ⊥ }
  · let oldMap : BoundedLatticeHom C (positiveInsertionCarrier C G p.element) :=
      positiveInsertionOldHom C G p.element
    let insertedMap : G → positiveInsertionCarrier C G p.element :=
      positiveInsertionInserted C G p.element
    let localSet : Set (positiveInsertionCarrier C G p.element) :=
      {z | ∃ (n : p.labels) (x : G), x ∈ p.generators ∧
        z = oldMap (p.pieces n) ⊓ insertedMap x}
    exact
      { Carrier := positiveInsertionCarrier C G p.element
        completeBooleanAlgebra := inferInstance
        dense := BooleanSubalgebra.closure
          (oldMap '' (p.oldDense : Set C) ∪ localSet)
        old := oldMap
        inserted := insertedMap }

end Paper
