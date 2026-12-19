import Paper.Tree.StationarySum
import Paper.Tree.BoundedSupportCardinality

/-!
# Cardinality of a proper support cut

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the final paragraph of section 4.2,
following Definition 4.11 on page 27. The cardinal parameters are those fixed on page 23,
and their countable-power identity is Lemma 4.5 on page 24.

The cut is the existing set of nodes whose tag and every unshifted scalar are below its
ordinal bound. Its node type lives one universe above the fixed cardinal parameters, so
`Cardinal.lift` expresses the same cardinality in the node universe.
-/

universe u

namespace Paper

/-- A support cut of `J_gamma` has cardinality exactly `theta` whenever its ordinal bound
lies in `[theta.ord, lambda.ord)`.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, the cardinality calculation after
Definition 4.11, page 27, using Lemma 4.5, page 24, and the fixed parameters on page 23.
The index type supplies `gamma < lambda`. There is no assumption that `gamma < beta`.
The universe lift on the right is necessary because the existing raw nodes and their
membership subtypes live in `Type (u + 1)`, whereas `theta` is a cardinal in universe `u`.

Proof: Write `K = J_gamma[beta]` and take `B = beta.ToType`, the small ordered copy of
ordinals below `beta`. Since `beta < lambda.ord = (Order.succ theta).ord`, the cardinal
successor equivalence gives `beta.card <= theta`. Since `theta.ord <= beta`, the initial
ordinal inclusion gives `theta <= beta.card`. Thus `|B| = theta`. Cantor's theorem gives
`aleph_0 < c < theta`, so zero, one, and every finite length marker lie below `beta`.

For a nonroot node of `K`, construction validity recovers its unique tag `xi` and unshifted
node `v` in `I_xi`. The support formula says `xi < beta` and every scalar in `v` is below
`beta`, including every entry of each triple. If `v` is terminal with `n` triples, record
`L(v) = n + 1`; flatten its triple entries at positions `3*i + m` for `i < n`, `m < 3`,
put its final scalar at position `3*n`, and pad the remaining positions with zero. If `v`
is a branch, record `L(v) = 0` and flatten all its entries at positions `3*i + m`.
Division with remainder by three recovers every branch entry. The length marker recovers
the terminal/branch choice, the finite triple count, and the final scalar position.
Therefore the marker and payload determine the entire unshifted node. No comparison
between different positions of a terminal node is imposed.

Encode the root by the constant-zero sequence in `Nat -> B`. Encode a nonroot node by
one in position zero, its tag in position one, its length marker in position two, and
its flattened payload in the remaining positions. The root marker distinguishes the root;
equality of two other encodings recovers their tags and unshifted nodes, hence their
identical literal shifts. This is an injection. Lift `B` to `Type (u + 1)` when comparing
with the actual node subtype. The function-space formula and Lemma 4.5 give the sequence
space cardinality `lift (theta ^ aleph_0) = lift theta`, so `|K| <= lift theta`.

For the reverse inequality, choose tag one if `gamma` is zero, and tag zero otherwise.
This tag differs from `gamma` and is below `theta.ord <= beta < lambda.ord`. For every
`a < theta.ord`, the scalar-only terminal `(a)` belongs to its stationary summand, since
all finite nodes belong to every `I_xi`. Its shifted image has support exactly `{xi, a}`,
so it belongs to `K`. Equality of these images recovers the unshifted scalar nodes by
construction validity, hence recovers `a`. Thus the family is injective. Lifting the small
index type `theta.ord.ToType` to the node universe gives `lift theta <= |K|`. Antisymmetry
of cardinal order proves the equality. The stationary branch restrictions only reduce the
upper-bound records; no additional branches or cardinal arithmetic hypotheses are assumed.
-/
theorem omittedTreeCut_cardinal (γ : (Cardinals.lam.{u}).ord.ToType) (β : Ordinal.{u})
    (hθβ : (Cardinals.theta.{u}).ord ≤ β) (hβlam : β < (Cardinals.lam.{u}).ord) :
    Cardinal.mk (omittedTreeCut γ β) = Cardinal.lift.{u + 1, u} Cardinals.theta.{u} := by
  classical
  let lam := (Cardinals.lam.{u}).ord
  let H := omittedTags γ
  let K := stationarySummands H (omittedTags_subset γ)
  let κ := Cardinal.lift.{u + 1, u} Cardinals.theta.{u}
  have hθ : Cardinal.aleph0 ≤ Cardinals.theta.{u} :=
    (Cardinal.cantor Cardinal.aleph0).le.trans (Cardinal.cantor Cardinals.c.{u}).le
  have hκ : Cardinal.aleph0 ≤ κ := by
    simpa only [κ, Cardinal.lift_aleph0] using Cardinal.lift_le.{u + 1, u}.mpr hθ
  have hpow : κ ^ Cardinal.aleph0 = κ := by
    have hθpow : Cardinals.theta.{u} ^ Cardinal.aleph0 = Cardinals.theta.{u} :=
      cardinal_bounds.{u}.2.2.2.1
    simpa only [κ, Cardinal.lift_power, Cardinal.lift_aleph0] using
      congrArg Cardinal.lift.{u + 1, u} hθpow
  have hβcard : β.card = Cardinals.theta.{u} :=
    (Cardinal.card_le_iff.mpr hβlam).antisymm (Cardinal.ord_le.mp hθβ)
  have hB : Cardinal.mk (Set.Iio β) = κ := by
    rw [Cardinal.mk_Iio_ordinal, hβcard]
  have h1θ : (1 : Ordinal.{u}) < (Cardinals.theta.{u}).ord := by
    simpa using Cardinal.ord_lt_ord.mpr (Cardinal.one_lt_aleph0.trans_le hθ)
  have hβpos : 0 < β := (zero_lt_one.trans h1θ).trans_le hθβ
  apply le_antisymm
  · let R := {v : RawNode (Set.Iio lam) // v.scalarSupport ⊆ Set.Iio β}
    let A := {xi : H // xi.val < β}
    let C := Option (A × R)
    let F : C → RawNode (TaggedSum.labels lam H) := fun c ↦
      match c with
      | none => .root
      | some p => TaggedSum.shift lam H p.1.val p.2.val
    have hrep (w : omittedTreeCut γ β) : ∃ c : C, F c = w.val.val := by
      by_cases hw : w.val.val = .root
      · exact ⟨none, hw.symm⟩
      · obtain hw' | ⟨xi, v, hv, hnv, heq⟩ := w.val.property
        · exact (hw hw').elim
        have hs : insert xi.val v.scalarSupport ⊆ Set.Iio β := by
          intro a ha
          exact w.property ⟨hw, xi, v, hv, hnv, heq, ha⟩
        exact ⟨some (⟨xi, hs (Set.mem_insert _ _)⟩,
          ⟨v, fun a ha ↦ hs (Set.mem_insert_of_mem _ ha)⟩), heq⟩
    have hcut : Cardinal.mk (omittedTreeCut γ β) ≤ Cardinal.mk C :=
      Cardinal.mk_le_of_injective (f := fun w ↦ Classical.choose (hrep w)) (by
        intro w w' heq
        apply Subtype.ext
        apply Subtype.ext
        exact (Classical.choose_spec (hrep w)).symm.trans
          ((congrArg F heq).trans (Classical.choose_spec (hrep w'))))
    have hA : Cardinal.mk A ≤ κ := by
      apply le_trans (Cardinal.mk_le_of_injective
        (f := fun xi : A ↦ (⟨xi.val.val, xi.property⟩ : Set.Iio β)) ?_) hB.le
      intro xi xi' heq
      apply Subtype.ext
      exact Subtype.ext (congrArg (fun a : Set.Iio β ↦ a.val) heq)
    have hR : Cardinal.mk R ≤ κ :=
      RawNode.cardinal_boundedSupport_le (Set.Iio lam) β hβpos κ hB.le hκ hpow
    apply hcut.trans
    simp only [C, Cardinal.mk_option, Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hκ (Cardinal.mul_le_of_le hκ hA hR)
      (Cardinal.one_le_aleph0.trans hκ)
  · obtain ⟨tag, htag, hne⟩ :
        ∃ tag : Ordinal.{u}, tag < (Cardinals.theta.{u}).ord ∧ tag ≠ (γ : Ordinal.{u}) := by
      by_cases hγ : (γ : Ordinal.{u}) = 0
      · exact ⟨1, h1θ, by simp [hγ]⟩
      · exact ⟨0, zero_lt_one.trans h1θ, Ne.symm hγ⟩
    let xi : H := ⟨tag, (htag.trans_le hθβ |>.trans hβlam), hne⟩
    let scalar : Set.Iio (Cardinals.theta.{u}).ord → Scalar (Set.Iio lam) :=
      fun a ↦ ⟨a.val, (a.property.trans_le hθβ).trans hβlam⟩
    let node (a : Set.Iio (Cardinals.theta.{u}).ord) : (omittedStationaryTree γ).Node :=
      ⟨TaggedSum.shift lam H xi (.terminal [] (scalar a)),
        Or.inr ⟨xi, .terminal [] (scalar a),
          terminal_mem_stationaryTree _ [] (scalar a), by simp, rfl⟩⟩
    have hnode (a : Set.Iio (Cardinals.theta.{u}).ord) : node a ∈ omittedTreeCut γ β := by
      change TaggedSum.support lam H K
        (TaggedSum.shift lam H xi (.terminal [] (scalar a))) ⊆ Set.Iio β
      rw [TaggedSum.support_shift lam (Cardinal.ord_pos.mpr (Cardinal.succ_pos _)) H
        (omittedTags_subset γ) K xi (.terminal [] (scalar a))
        (terminal_mem_stationaryTree _ [] (scalar a)) (by simp)]
      intro b hb
      rcases hb with hb | hb
      · exact hb ▸ htag.trans_le hθβ
      · have hb' : b = a.val := by simpa [RawNode.scalarSupport, scalar] using hb
        exact hb' ▸ a.property.trans_le hθβ
    have hinj : Function.Injective (fun a ↦ (⟨node a, hnode a⟩ : omittedTreeCut γ β)) := by
      intro a b heq
      have heq' : TaggedSum.blockEmbedding lam H xi (scalar a) =
          TaggedSum.blockEmbedding lam H xi (scalar b) := by
        have heq' := congrArg (fun w : omittedTreeCut γ β ↦ w.val.val) heq
        exact (RawNode.terminal.inj heq').2
      have hs := (TaggedSum.blockEmbedding lam H xi).injective heq'
      exact Subtype.ext (congrArg (fun a : Scalar (Set.Iio lam) ↦ a.val) hs)
    have hlow := Cardinal.mk_le_of_injective hinj
    simpa only [Cardinal.mk_Iio_ordinal, Cardinal.card_ord] using hlow

end Paper
