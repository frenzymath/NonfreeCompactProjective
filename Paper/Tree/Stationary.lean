import Paper.Tree.SupremumSelected
import Paper.SetTheory.DisjointStationary

/-!
# The stationary-supremum trees `I_gamma`

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Definition 4.10 and the
restriction-closure paragraph following it, p. 26; Lemma 4.9, p. 25, supplies the
fixed family of allowed suprema. The cardinal parameters are those fixed after
Definition 4.4, p. 23, as implemented in `Paper.Cardinals`.

We choose the family once, using the small ordered copy of the ordinals below
`lambda` already used by Lemma 4.9. Its image under the canonical ordinal coercion
is the allowed set for the existing `supremumSelectedCarrier`. The tree's carrier
is this explicit predicate; the independent tree-validity theorem supplies only
the proof of restriction closure. All finite terminal nodes are included, with
no comparison between their distinct positions. Infinite branches must increase
across consecutive triples and have their scalar supremum in the assigned set.
-/

universe u

namespace Paper

/-- Fix once the family `(S_gamma)` supplied by Lemma 4.9, p. 25, for use in
Definition 4.10, p. 26 of `literature/nonfree_tree_algebra_lecture.pdf`.
Both indices and members are the small ordered copy of ordinals below `lambda`.
The family is chosen from a named existence theorem, rather than postulated data. -/
noncomputable def stationaryFamily :
    (Cardinals.lam.{u}).ord.ToType → Set (Cardinals.lam.{u}).ord.ToType :=
  Classical.choose exists_disjoint_stationary_family.{u}

/-- The fixed family has all properties of Lemma 4.9, p. 25 of
`literature/nonfree_tree_algebra_lecture.pdf`: stationarity, the strict lower
bound by `theta`, countable cofinality, and disjointness for distinct indices.

Proof: apply the specification of the witness chosen from Lemma 4.9. The upper
bound by `lambda` is intrinsic to the type of the members. -/
theorem stationaryFamily_spec :
    (∀ γ, IsStationary (stationaryFamily.{u} γ)) ∧
    (∀ γ, ∀ δ ∈ stationaryFamily.{u} γ,
      (Cardinals.theta.{u}).ord < (δ : Ordinal.{u}) ∧
        (δ : Ordinal.{u}).cof = Cardinal.aleph0) ∧
    Pairwise (fun γ γ' ↦ Disjoint (stationaryFamily.{u} γ) (stationaryFamily.{u} γ')) :=
  Classical.choose_spec exists_disjoint_stationary_family.{u}

/-- The chosen `S_gamma` regarded as a set of actual ordinal labels, as used for
the supremum test in Definition 4.10, p. 26 of
`literature/nonfree_tree_algebra_lecture.pdf`. Taking the image of the canonical
coercion preserves exactly the members of the small stationary set. -/
noncomputable def stationarySuprema (γ : (Cardinals.lam.{u}).ord.ToType) :
    Set (Ordinal.{u}) :=
  (fun δ : (Cardinals.lam.{u}).ord.ToType ↦ (δ : Ordinal.{u})) '' stationaryFamily γ

/-- Membership in the ordinal version of `S_gamma` is witnessed by the same
label in the chosen small stationary set (Definition 4.10, p. 26).

Proof: this is the defining membership condition for the image of a set. -/
theorem mem_stationarySuprema_iff (γ : (Cardinals.lam.{u}).ord.ToType)
    (α : Ordinal.{u}) :
    α ∈ stationarySuprema γ ↔
      ∃ δ ∈ stationaryFamily γ, (δ : Ordinal.{u}) = α :=
  Iff.rfl

/-- The tree `I_gamma` of Definition 4.10, p. 26 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Its data are the explicit supremum-selected carrier: the root and all finite
nodes are present, and precisely the increasing infinite branches whose scalar
supremum lies in the fixed `S_gamma` are present. The first two inequalities in
each triple are already part of `Triple`. For restriction closure, take the
tree supplied by `supremumSelectedCarrier_isTree`, move membership to that tree,
apply its restriction closure, and move membership back to the explicit carrier.
Thus only a proof, and no carrier data, is obtained from tree validity. -/
noncomputable def stationaryTree (γ : (Cardinals.lam.{u}).ord.ToType) :
    Tree (Set.Iio (Cardinals.lam.{u}).ord) where
  carrier := supremumSelectedCarrier (Cardinals.lam.{u}).ord (stationarySuprema γ)
  root_mem := trivial
  restrict_mem := by
    rcases supremumSelectedCarrier_isTree (Cardinals.lam.{u}).ord
      (stationarySuprema γ) with ⟨J, hJ⟩
    intro v hv i m
    exact (hJ _).1 (J.restrict_mem ((hJ _).2 hv) i m)

/-- Membership in `I_gamma` is the explicit predicate of Definition 4.10, p. 26.

Proof: the carrier field of `stationaryTree` is that predicate by definition. -/
theorem mem_stationaryTree_iff (γ : (Cardinals.lam.{u}).ord.ToType)
    (v : RawNode (Set.Iio (Cardinals.lam.{u}).ord)) :
    v ∈ stationaryTree γ ↔
      v ∈ supremumSelectedCarrier (Cardinals.lam.{u}).ord (stationarySuprema γ) :=
  Iff.rfl

/-- Every finite node belongs to every `I_gamma`, including a scalar with no
preceding triples and nodes whose terminal scalar is below an earlier scalar
(Definition 4.10 and its following paragraph, p. 26).

Proof: the finite-node case of the explicit carrier predicate is `True`. -/
theorem terminal_mem_stationaryTree (γ : (Cardinals.lam.{u}).ord.ToType)
    (triples : List (Triple (Set.Iio (Cardinals.lam.{u}).ord)))
    (scalar : Scalar (Set.Iio (Cardinals.lam.{u}).ord)) :
    RawNode.terminal triples scalar ∈ stationaryTree γ :=
  trivial

/-- An infinite branch belongs to `I_gamma` exactly under the consecutive-triple
inequality and the prescribed supremum condition (Definition 4.10, p. 26).
The inequalities inside each triple are enforced by its order-embedding type.

Proof: reduce the branch case of the explicit carrier predicate. -/
theorem branch_mem_stationaryTree_iff (γ : (Cardinals.lam.{u}).ord.ToType)
    (f : ℕ → Triple (Set.Iio (Cardinals.lam.{u}).ord)) :
    RawNode.branch f ∈ stationaryTree γ ↔
      (∀ n : ℕ, ((f n) 2).val < ((f (n + 1)) 0).val) ∧
        branchSup f ∈ stationarySuprema γ :=
  Iff.rfl

end Paper
