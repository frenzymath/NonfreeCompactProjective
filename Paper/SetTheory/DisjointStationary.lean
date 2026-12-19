import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Paper.Cardinal.Bounds
import Paper.Ordinal.CountableCofinalityStationary
import Paper.Ordinal.StationaryTail
import Paper.SetTheory.Cardinals

/-!
# Disjoint stationary sets for the tree construction

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.9, page 25, with the
cardinal choices after Definition 4.4 on page 23 and stationarity in Definition 4.6.

The ambient ordered type is `Cardinals.lam.ord.ToType`, Mathlib's copy in the same
universe of the ordinals strictly below `Cardinals.lam.ord`. Its order isomorphism
`Ordinal.ToType.mk` from that bounded ordinal subtype shows that `IsStationary`
expresses stationarity in the required initial ordinal. The family has one index
for every ordinal below it, and the type supplies the upper bound on every member.
-/

universe u

namespace Paper

/-- There are `lambda` pairwise disjoint stationary subsets of the ordinals below
`lambda`, all consisting of ordinals strictly above `theta` with countable cofinality.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.9 and its proof, page 25.
Here `lambda` and `theta` are the cardinals fixed after Definition 4.4, interpreted as
their initial ordinals. Both indices and members use the small ordered copy
`Cardinals.lam.ord.ToType`. Thus the upper bounds are intrinsic, and stationarity
is relative to `lambda`. The canonical coercion to `Ordinal` recovers each label.
The sets are not required to exhaust the ordinals of countable cofinality.

Proof: Cantor's theorem and cardinal successor give
`aleph_0 < c < theta < lambda`. Lemma 4.5 gives regularity of `lambda`.
By Example 4.7 the ordinals below `lambda` of cofinality `aleph_0` form a stationary
set. Deleting its bounded initial segment through `theta` leaves a stationary set
`T`, by Lemma 4.8. Every `beta` in `T` satisfies `theta < beta < theta^+`, so its
cardinality is exactly `theta`: its size is at least `theta` by the initial-ordinal
comparison and at most `theta` by cardinal successor. Choose bijections
`e_beta : theta -> beta` for all `beta` in `T`. These are arbitrary bijections,
with no order-preservation requirement.

For `alpha < lambda` and `i < theta`, put
`A(alpha,i) = {beta in T | alpha < beta and e_beta(i) = alpha}`.
For fixed `alpha`, these sets partition the stationary tail of `T` above `alpha`,
since every `alpha < beta` has exactly one position in the bijection `e_beta`.
There are `theta < cf(lambda) = lambda` cells. If they were all nonstationary,
the small-union theorem would make their union nonstationary, a contradiction.
Choose the least `i(alpha) < theta` for which `A(alpha,i(alpha))` is stationary.

Some fibre of the map `alpha -> i(alpha)` has cardinality greater than `theta`.
Otherwise its `theta` fibres, each of size at most `theta`, would cover `lambda`
with total size at most `theta * theta = theta`, contradicting `theta < lambda`.
Fix such a fibre over `i_star`. As a subset of `lambda` it has size at most
`lambda`, and cardinal successor makes its size at least `theta^+ = lambda`.
Enumerate it without repetition as `(alpha_gamma)` for `gamma < lambda`.
Set `S_gamma = A(alpha_gamma,i_star)`. Each is stationary by the choice of
`i(alpha_gamma) = i_star`, and every member lies in `T`, hence is above `theta`
and has cofinality `aleph_0`. If `beta` belongs to both `S_gamma` and `S_gamma'`,
then `e_beta(i_star) = alpha_gamma = alpha_gamma'`. The enumeration has no
repetitions, so `gamma = gamma'`. Thus sets with distinct indices are disjoint.
-/
theorem exists_disjoint_stationary_family :
    ∃ S : (Cardinals.lam.{u}).ord.ToType → Set (Cardinals.lam.{u}).ord.ToType,
      (∀ γ, IsStationary (S γ)) ∧
      (∀ γ, ∀ δ ∈ S γ,
        (Cardinals.theta.{u}).ord < (δ : Ordinal.{u}) ∧
          (δ : Ordinal.{u}).cof = Cardinal.aleph0) ∧
      Pairwise (fun γ γ' ↦ Disjoint (S γ) (S γ')) := by
  classical
  let L := (Cardinals.lam.{u}).ord.ToType
  let I := (Cardinals.theta.{u}).ord.ToType
  have hL : Cardinal.mk L = Cardinals.lam.{u} := Cardinal.mk_ord_toType _
  have hI : Cardinal.mk I = Cardinals.theta.{u} := Cardinal.mk_ord_toType _
  have htheta : Cardinal.aleph0 ≤ Cardinals.theta.{u} := by
    unfold Cardinals.theta
    exact Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le
  have hreg : (Cardinals.lam.{u}).IsRegular := by
    exact cardinal_bounds.{u}.1
  have hlt : Cardinals.theta.{u} < Cardinals.lam.{u} := Order.lt_succ _
  have hunc : Cardinal.aleph0 < Cardinals.lam.{u} := htheta.trans_lt hlt
  have hcof : Order.cof L = Cardinals.lam.{u} := by
    rw [Ordinal.cof_toType, hreg.cof_ord]
  let b : L := Ordinal.ToType.mk ⟨Cardinals.theta.{u}.ord,
    Cardinal.ord_lt_ord.mpr hlt⟩
  let T : Set L :=
    {δ | (δ : Ordinal.{u}).cof = Cardinal.aleph0} ∩ Set.Ioi b
  have hT : IsStationary T :=
    (stationary_tail hreg hunc (countable_cofinality_stationary hreg hunc) b).1
  -- Inverse enumerations suffice: every initial segment embeds into the theta-sized index type.
  have he (β : L) : Nonempty (Set.Iio β ↪ I) := by
    apply (Cardinal.le_def _ _).mp
    rw [hI]
    apply Order.le_of_lt_succ
    have hβ := Cardinal.mk_Iio_lt β (by simp [L])
    simpa only [hL, Cardinals.lam] using hβ
  let e : ∀ β : L, Set.Iio β ↪ I := fun β ↦ Classical.choice (he β)
  let A : L → I → Set L := fun α i ↦
    {β | β ∈ T ∧ ∃ h : α < β, e β ⟨α, h⟩ = i}
  have hcover (α : L) : (⋃ i, A α i) = T ∩ Set.Ioi α := by
    ext β
    constructor
    · intro hβ
      obtain ⟨i, hβ⟩ := Set.mem_iUnion.mp hβ
      exact ⟨hβ.1, hβ.2.choose⟩
    · rintro ⟨hβ, hαβ⟩
      exact Set.mem_iUnion.mpr ⟨e β ⟨α, hαβ⟩, hβ, hαβ, rfl⟩
  have hcell (α : L) : ∃ i : I, IsStationary (A α i) := by
    apply (isStationary_iUnion_iff (by rw [hcof]; exact hunc.ne') ?_).mp
    · rw [hcover]
      exact (stationary_tail hreg hunc hT α).1
    · simpa only [Cardinal.lift_id, hI, hcof] using hlt
  -- Select one stationary cell in every row, then find a column with lambda many selections.
  choose f hf using hcell
  have hlarge : ∃ i : I, Cardinals.theta.{u} < Cardinal.mk (f ⁻¹' {i}) := by
    by_contra h
    have hsmall : ∀ i : I, Cardinal.mk (f ⁻¹' {i}) ≤ Cardinals.theta.{u} := by
      simpa only [not_exists, not_lt] using h
    have hbound := Cardinal.mk_le_mk_mul_of_mk_preimage_le f hsmall
    rw [hL, hI, Cardinal.mul_eq_self htheta] at hbound
    exact hlt.not_ge hbound
  obtain ⟨i, hi⟩ := hlarge
  have hsize : Cardinal.mk (f ⁻¹' {i}) = Cardinal.mk L := by
    apply le_antisymm (Cardinal.mk_set_le _)
    rw [hL]
    exact Order.succ_le_iff.mpr hi
  let g : L ≃ (f ⁻¹' {i}) := Classical.choice (Cardinal.eq.mp hsize.symm)
  refine ⟨fun γ ↦ A (g γ).val i, ?_, ?_, ?_⟩
  · intro γ
    have hgi : f (g γ).val = i := (g γ).prop
    simpa only [hgi] using hf (g γ).val
  · intro γ δ hδ
    have hδT := hδ.1
    refine ⟨?_, hδT.1⟩
    have hbd : b < δ := hδT.2
    have hbd' : (b : Ordinal.{u}) < (δ : Ordinal.{u}) :=
      Ordinal.ToType.mk.symm.strictMono hbd
    simpa only [b, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hbd'
  · intro γ γ' hne
    apply Set.disjoint_left.mpr
    intro β hβ hβ'
    obtain ⟨h, heq⟩ := hβ.2
    obtain ⟨h', heq'⟩ := hβ'.2
    have heqα : (g γ).val = (g γ').val :=
      congrArg (fun x : Set.Iio β ↦ x.val) ((e β).injective (heq.trans heq'.symm))
    exact hne (g.injective (Subtype.ext heqα))

end Paper
