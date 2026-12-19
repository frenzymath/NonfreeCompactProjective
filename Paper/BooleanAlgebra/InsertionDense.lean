import Paper.BooleanAlgebra.BinaryRectangle
import Paper.BooleanAlgebra.DenseRegularRestriction
import Paper.BooleanAlgebra.GeneratedRestriction
import Paper.BooleanAlgebra.InsertionCoordinates

/-!
# Density and regularity of the dense part of one insertion

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.3,
pp. 44--45, especially the proof paragraph "The dense algebras" on p. 45.

For the nonzero branch of Definition 7.1, the locally generated subalgebra is
order dense in the new complete algebra, and the old dense algebra embeds
regularly into it. The commuting equality in the statement specifies the
inclusion using the old-stage map of the existing insertion construction.
-/

universe u

namespace Paper

/-- The dense part of a nonzero insertion is order dense, and contains the old
dense algebra regularly, via the old-stage map.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Proposition 7.3,
pp. 44--45, proof paragraph "The dense algebras" on p. 45; the construction is
Definition 7.1 on p. 43.

Proof. Write `A = p.oldDense`, `u = p.element`, `a_n = p.pieces n`, and
`I = booleanInsertion p`. First, the join of the `a_n` in `C` is `u`. Every
piece is below `u`. If their join were strictly below `u`, density of `A` would
give a positive `a` in `A` below the difference. This `a` would be disjoint
from every piece, contradicting `p.pieces_maximal`.

For each `n`, the map `g ↦ I.old (a_n) ⊓ I.inserted g` is a Boolean
homomorphism into the relative interval below `I.old (a_n)`. Its unit is that
old piece, its zero is zero, and complement is relative complement there.
Every element of `G` is a finite Boolean expression in `p.generators`.
Restricting such an expression to `a_n` gives the same expression in the local
generators, with `a_n` as unit. Since the old piece and all these generators
belong to `I.dense`, so does the restriction of every `g` in `G`.

Let `z` be positive in `I.Carrier`. If its first coordinate is positive,
density of `A` supplies a positive old `a` below that coordinate. In
particular `a ≤ uᶜ`, so its old image has second coordinate zero, lies below
`z`, and belongs to `I.dense`. If the first coordinate is zero, the second
is positive. Density of the coproduct in its completion and the rectangle
test (Lemma 2.17) give a positive rectangle `l ⊓ g` below that coordinate,
where `l` belongs to `C ↾ u` and `g` belongs to `G`. By Lemma 6.2 and the
join equality above, `l = ⨆ n, l ⊓ a_n`; some `l ⊓ a_n` is therefore
positive. Choose a positive old `a` in `A` below it. The element
`I.old a ⊓ (I.old (a_n) ⊓ I.inserted g)` belongs to `I.dense`, is the
rectangle `a ⊓ g`, is positive by Lemma 2.17, and lies below `z`. Thus
`I.dense` is order dense in `I.Carrier`.

The old image of `A` is among the generators of `I.dense`, so the old
homomorphism restricts to a homomorphism `i : A → I.dense` with the displayed
commuting equality. The coordinate result for Proposition 7.3 makes the old
map injective and preserves all joins, hence `i` is injective as well. For
regularity, take a maximal antichain `M` of `A`. Density of `A` in `C` makes
its ambient image a maximal antichain in `C`: a positive element of `C`
bounds a positive element of `A`, which meets a member of `M`. Consequently
its join in `C` is top. Preservation of joins by the old embedding makes the
join of its image top in `I.Carrier`. Meeting a positive element of
`I.dense` with this join and distributing the meet shows that it meets one
image member. Injectivity and preservation of bottom and meets also preserve
positivity and pairwise disjointness of `M`. Its image is therefore a maximal
antichain in `I.dense`, which is precisely regularity of `i`.
-/
theorem booleanInsertion_dense_regular {C G : Type u} [CompleteBooleanAlgebra C]
    [BooleanAlgebra G] (p : BooleanInsertionParameters C G) (hu : p.element ≠ ⊥) :
    IsOrderDense ((booleanInsertion p).dense : Set (booleanInsertion p).Carrier) ∧
      ∃ i : BoundedLatticeHom p.oldDense (booleanInsertion p).dense,
        (booleanInsertion p).dense.subtype.comp i =
            (booleanInsertion p).old.comp p.oldDense.subtype ∧
          BooleanAlgebra.IsRegularEmbedding i := by
  classical
  let : Nontrivial G := p.nontrivial
  let old := positiveInsertionOldHom C G p.element
  let ins := positiveInsertionInserted C G p.element
  let localSet : Set (positiveInsertionCarrier C G p.element) :=
    {z | ∃ (n : p.labels) (x : G), x ∈ p.generators ∧ z = old (p.pieces n) ⊓ ins x}
  let A := BooleanSubalgebra.closure (old '' (p.oldDense : Set C) ∪ localSet)
  unfold booleanInsertion
  rw [dite_eq_right hu]
  change IsOrderDense (A : Set (positiveInsertionCarrier C G p.element)) ∧
    ∃ i : BoundedLatticeHom p.oldDense A,
      A.subtype.comp i = old.comp p.oldDense.subtype ∧ BooleanAlgebra.IsRegularEmbedding i
  have hcoord := positiveInsertion_coordinates (C := C) (G := G) p.element
    (bot_lt_iff_ne_bot.mpr hu)
  have hold : BooleanAlgebra.IsJoinPreservingEmbedding old := hcoord.1
  have hmem : ∀ a ∈ p.oldDense, old a ∈ A := by
    intro a ha
    exact BooleanSubalgebra.subset_closure (Or.inl ⟨a, ha, rfl⟩)
  obtain ⟨j, _, hjval⟩ := hcoord.2.2.2.2.2
  have hlocal (n : p.labels) (g : G) : old (p.pieces n) ⊓ ins g ∈ A := by
    have h := inf_hom_mem_of_generates A (OrderHomClass.mono old (p.pieces_le n)) j
      (hmem _ (p.pieces_mem n)) p.generators p.generators_generate
      (fun x hx ↦ by
        rw [hjval]
        exact BooleanSubalgebra.subset_closure (Or.inr ⟨n, x, hx, rfl⟩)) g
    simpa only [hjval] using h
  refine ⟨?_, BooleanAlgebra.regularEmbedding_dense_restriction p.oldDense
    p.oldDense_dense A old hold hmem⟩
  let K := insertionCoproduct C G p.element
  let E := insertionCompletion C G p.element
  have hright (a : C) (g : G) (ha : a ≤ p.element) :
      (old a ⊓ ins g).2 =
        E.embedding (K.inclusion false ⟨a, ha⟩ ⊓ K.inclusion true g) := by
    change E.embedding (K.inclusion false ⟨a ⊓ p.element, inf_le_right⟩) ⊓
      E.embedding (K.inclusion true g) = _
    rw [← map_inf]
    rw [show (⟨a ⊓ p.element, inf_le_right⟩ : BooleanInterval p.element) =
      ⟨a, ha⟩ from Subtype.ext (inf_eq_left.mpr ha)]
  have hntr : Nontrivial (BooleanInterval p.element) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    exact hu (congrArg Subtype.val h).symm
  let : ∀ i, Nontrivial (insertionFactor C G p.element i) := by
    intro i
    cases i
    · exact hntr
    · exact p.nontrivial
  have hrect := binaryRectangleTest K.inclusion K.isCoproduct
  intro z hz
  by_cases hz1 : z.1 = ⊥
  · have hz2 : z.2 ≠ ⊥ := by
      intro h
      exact hz.ne' (Prod.ext hz1 h)
    obtain ⟨_, ⟨k, rfl⟩, hkpos, hkz⟩ := E.orderDense z.2 (bot_lt_iff_ne_bot.mpr hz2)
    have hk : k ≠ ⊥ := by
      intro h
      apply hkpos.ne'
      rw [h, map_bot]
    obtain ⟨l, g, hl, hg, hlg⟩ := hrect.2 k hk
    have hlval : l.val ≠ ⊥ := fun h ↦ hl (Subtype.ext h)
    obtain ⟨a, ha, hapos, hal⟩ := p.oldDense_dense l.val (bot_lt_iff_ne_bot.mpr hlval)
    obtain ⟨n, hna⟩ := p.pieces_maximal a ha hapos (hal.trans l.property)
    let b := a ⊓ p.pieces n
    have hb : b ≠ ⊥ := by simpa only [b, disjoint_iff, inf_comm] using hna
    have hbmem : b ∈ p.oldDense := p.oldDense.inf_mem ha (p.pieces_mem n)
    have hbl : b ≤ l.val := inf_le_left.trans hal
    have hbu : b ≤ p.element := hbl.trans l.property
    have hbpiece : old b ≤ old (p.pieces n) := OrderHomClass.mono old inf_le_right
    have hnewmem : old b ⊓ ins g ∈ A := by
      have h := A.inf_mem (hmem b hbmem) (hlocal n g)
      rwa [← inf_assoc, inf_eq_left.mpr hbpiece] at h
    have hrectpos : K.inclusion false ⟨b, hbu⟩ ⊓ K.inclusion true g ≠ ⊥ :=
      (hrect.1 _ _).mpr ⟨fun h ↦ hb (congrArg Subtype.val h), hg⟩
    refine ⟨old b ⊓ ins g, hnewmem, bot_lt_iff_ne_bot.mpr ?_, ?_⟩
    · intro hzero
      have hsecond := congrArg Prod.snd hzero
      rw [hright b g hbu] at hsecond
      apply hrectpos
      apply E.embedding_injective
      exact hsecond.trans (map_bot E.embedding).symm
    · constructor
      · change (old b).1 ⊓ (ins g).1 ≤ z.1
        change (old b).1 ⊓ ⊥ ≤ z.1
        rw [inf_bot_eq]
        exact bot_le
      · rw [hright b g hbu]
        calc
          E.embedding (K.inclusion false ⟨b, hbu⟩ ⊓ K.inclusion true g) ≤
              E.embedding (K.inclusion false l ⊓ K.inclusion true g) :=
            OrderHomClass.mono E.embedding
              (inf_le_inf (OrderHomClass.mono (K.inclusion false) hbl) le_rfl)
          _ ≤ E.embedding k := OrderHomClass.mono E.embedding hlg
          _ ≤ z.2 := hkz
  · have hz1val : z.1.val ≠ ⊥ := fun h ↦ hz1 (Subtype.ext h)
    obtain ⟨a, ha, hapos, haz⟩ := p.oldDense_dense z.1.val
      (bot_lt_iff_ne_bot.mpr hz1val)
    have hac : a ≤ p.elementᶜ := haz.trans z.1.property
    have hau : a ⊓ p.element = ⊥ := by
      apply le_bot_iff.mp
      calc
        a ⊓ p.element ≤ p.elementᶜ ⊓ p.element := inf_le_inf hac le_rfl
        _ = ⊥ := compl_inf_self _
    refine ⟨old a, hmem a ha, bot_lt_iff_ne_bot.mpr ?_, ?_⟩
    · intro hzero
      apply hapos.ne'
      apply hold.1
      exact hzero.trans (map_bot old).symm
    · constructor
      · change a ⊓ p.elementᶜ ≤ z.1.val
        exact inf_le_left.trans haz
      · change E.embedding (K.inclusion false ⟨a ⊓ p.element, inf_le_right⟩) ≤ z.2
        have hcut : (⟨a ⊓ p.element, inf_le_right⟩ : BooleanInterval p.element) = ⊥ :=
          Subtype.ext hau
        rw [hcut, map_bot, map_bot]
        exact bot_le

end Paper
