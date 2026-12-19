import Paper.Tree.TaggedSumSupport

/-!
# Reading support from a tagged summand

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.11, pp. 26–27.
The nonroot uniqueness assertion of construction validity identifies any displayed support
witness with its tag and unshifted source node.
-/

noncomputable section

universe u

namespace Paper.TaggedSum

/-- The support of a displayed nonroot node is precisely its tag together with
all labels of its unshifted form (Definition 4.11, p. 27).

Proof: construction validity gives a unique representing pair for the shifted
nonroot node. Any witness in the support predicate is therefore the displayed
pair, so it contributes precisely the displayed tag and unshifted labels.
Conversely that displayed pair witnesses membership for each such label. -/
theorem support_shift (lam : Ordinal.{u}) (hlam : 0 < lam)
    (H : Set (Ordinal.{u})) (hH : H ⊆ Set.Iio lam)
    (K : H → Tree (Set.Iio lam)) (xi : H)
    (v : RawNode (Set.Iio lam)) (hv : v ∈ K xi) (hnv : v ≠ .root) :
    support lam H K (shift lam H xi v) = insert xi.val v.scalarSupport := by
  have hshift : shift lam H xi v ≠ .root := by
    cases v with
    | root => exact (hnv rfl).elim
    | terminal triples scalar => cases triples <;> simp [shift]
    | branch f => simp [shift]
  have hmem : shift lam H xi v ∈ carrier lam H K :=
    Or.inr ⟨xi, v, hv, hnv, rfl⟩
  obtain ⟨p, hp, huniq⟩ :=
    (construction_validity lam hlam H hH K).2.1 _ hmem hshift
  ext a
  constructor
  · rintro ⟨_, xi', v', hv', hnv', heq, ha⟩
    have hpair : (xi', v') = (xi, v) :=
      (huniq (xi', v') ⟨hv', hnv', heq⟩).trans
        (huniq (xi, v) ⟨hv, hnv, rfl⟩).symm
    obtain ⟨hxi, hvv⟩ := Prod.mk.inj hpair
    simpa only [hxi, hvv] using ha
  · intro ha
    exact ⟨hshift, xi, v, hv, hnv, rfl, ha⟩

end Paper.TaggedSum
