import Paper.Tree.Basic
import Paper.SetTheory.CardinalParameters
import Paper.Cardinal.Bounds
import Paper.Ordinal.ClubMathlib
import Paper.Ordinal.TailClub

/-!
# A club of bounds for the branch recursion

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.17, printed page 32,
with the inputs specified immediately before Lemma 4.16 on printed page 31.

The cardinal parameters are those of Definition 4.4. The ambient type
`lambda.ord.ToType` represents the ordinals strictly below the initial ordinal of `lambda`.
A finite prefix uses the existing `Triple` type over that initial segment. Its scalar-bound
proof and the lower bound on the input ordinal are explicit arguments of `R`, so `R` needs
to be defined only on admissible inputs. There is no ordering requirement between successive
triples, and there is no monotonicity assumption on `R`.
-/

namespace Paper

universe u

/-- A rule assigning an ordinal below `lambda` to each admissible recursion input has
a club of limit endpoints above `theta` that bound every output starting below the endpoint.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.17 and its proof,
printed page 32; the input convention preceding Lemma 4.16, printed page 31;
Definition 4.4 and Lemma 4.5 for the fixed cardinal parameters, printed pages 23--24.

Proof: Write `theta` and `lambda` for the fixed cardinals, and read them as their
initial ordinals in ordinal comparisons. Lemma 4.5 makes `lambda` uncountable and
regular. Every `alpha < lambda` has cardinality at most `theta`, since `lambda` is
the successor cardinal of `theta`. There are consequently at most `theta` ordinals
`beta < alpha`. For each such `beta`, a list of `k` triples below `beta` is specified
by `3 * k` ordinals below `beta`. Each fixed finite length has at most `theta`
possibilities, and the countable union over lengths still has at most `theta`.
Restricting the triples to increasing triples only reduces this number. The proof
arguments of `R` do not contribute choices, by proof irrelevance. Thus the outputs
on all admissible inputs with `beta < alpha` form a set of size at most `theta`.

Let `F(alpha)` be the ordinal supremum of these outputs together with `theta` and
`alpha`. Regularity and `theta < lambda` imply `F(alpha) < lambda`. Also
`F(alpha) >= alpha`, and `F` is nondecreasing because the set of inputs increases
with `alpha`. Let `C` consist of the limit ordinals `delta < lambda` above `theta`
such that `F(alpha) < delta` for every `alpha < delta`.

To show closure, let `delta < lambda` be the supremum of a nonempty subset `D` of
`C`. If `D` has a largest element, `delta` is that element and belongs to `C`.
Otherwise `delta` is a nonzero limit ordinal: a successor supremum would have to
be attained, giving a largest element of `D`. Any element of `D` shows
`delta > theta`. For each `alpha < delta`, the supremum property gives
`epsilon` in `D` with `alpha < epsilon`, and then
`F(alpha) < epsilon <= delta`. Thus `delta` belongs to `C` in this case too.
This is exactly the nonempty-supremum closure in `IsClosedIn`.

For unboundedness, choose `alpha_0 < lambda` strictly above `theta` and any
prescribed bound, and define `alpha_(n+1) = F(alpha_n) + 1`. An infinite initial
ordinal is a limit, so these successors remain below `lambda`. The sequence is
strictly increasing because `F(alpha_n) >= alpha_n`. Its supremum `delta` is
below `lambda` by regularity and `aleph0 < lambda`. It is a limit strictly above
`alpha_0`. If `alpha < delta`, some `n` satisfies `alpha <= alpha_n`, whence
`F(alpha) <= F(alpha_n) < alpha_(n+1) < delta`. Thus `delta` lies in `C`,
strictly above the prescribed bound, proving the strict unboundedness in `IsClubIn`.

Finally, for `delta` in `C` and an admissible `(beta, sigma)` with `beta < delta`,
limitness gives `beta + 1 < delta`. The output `R(beta, sigma)` occurs in the
supremum defining `F(beta + 1)`, so
`R(beta, sigma) <= F(beta + 1) < delta`, as required. Empty prefixes and the
boundary input `beta = theta` are included throughout the counting and bounding.
-/
theorem club_recursion_bounds
    (R : (β : lambda.{u}.ord.ToType) → theta.{u}.ord ≤ (β : Ordinal.{u}) →
      (σ : List (Triple (Set.Iio lambda.{u}.ord))) →
      (∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})) →
      lambda.{u}.ord.ToType) :
    ∃ C : Set lambda.{u}.ord.ToType,
      IsClubIn lambda.{u} C ∧
      ∀ δ ∈ C,
        theta.{u}.ord < (δ : Ordinal.{u}) ∧
        Order.IsSuccLimit (δ : Ordinal.{u}) ∧
        ∀ (β : lambda.{u}.ord.ToType) (hβ : theta.{u}.ord ≤ (β : Ordinal.{u}))
          (σ : List (Triple (Set.Iio lambda.{u}.ord)))
          (hσ : ∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})),
          β < δ → R β hβ σ hσ < δ := by
  classical
  have hθ : Cardinal.aleph0 ≤ theta.{u} :=
    Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le
  have hlt : theta.{u} < lambda.{u} := Order.lt_succ _
  have hreg : lambda.{u}.IsRegular := cardinal_bounds.{u}.1
  have hunc : Cardinal.aleph0 < lambda.{u} := hθ.trans_lt hlt
  let L := lambda.{u}.ord.ToType
  have hcof : Order.cof L = lambda.{u} := by
    rw [Ordinal.cof_toType, hreg.cof_ord]
  have : NoMaxOrder L := Cardinal.noMaxOrder hreg.aleph0_le
  have : IsRegularCardinalOrder L := ⟨by
    rw [Ordinal.type_toType, hcof]⟩
  have hcoe : StrictMono (fun a : L ↦ (a : Ordinal.{u})) :=
    (Subtype.strictMono_coe _).comp Ordinal.ToType.mk.symm.strictMono
  have htail (b : L) : IsClub (Set.Ioi b) :=
    (isClubIn_iff_isClub hreg.aleph0_le).mp (strict_tail_is_club hreg hunc b)
  have hbound (β : L) : ∃ b : L,
      β < b ∧ ∀ (hβ : theta.{u}.ord ≤ (β : Ordinal.{u}))
        (σ : List (Triple (Set.Iio lambda.{u}.ord)))
        (hσ : ∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})),
        R β hβ σ hσ ≤ b := by
    let P := {σ : List (Triple (Set.Iio lambda.{u}.ord)) //
      ∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})}
    let B := List (Fin 3 → (β : Ordinal.{u}).ToType)
    let e : P → B := fun σ ↦ σ.val.attach.map fun t m ↦
      Ordinal.ToType.mk ⟨(t.val m).val, σ.prop t.val t.prop m⟩
    have he : Function.Injective e := by
      intro σ τ h
      have hh := congrArg
        (List.map (fun (t : Fin 3 → (β : Ordinal.{u}).ToType) m ↦
          (t m : Ordinal.{u}))) h
      have hmap : σ.val.map (fun t m ↦ (t m).val) =
          τ.val.map (fun t m ↦ (t m).val) := by
        simpa [e, List.map_map, Ordinal.ToType.toOrd] using hh
      apply Subtype.ext
      apply List.map_injective_iff.mpr ?_ hmap
      intro t t' htt'
      apply DFunLike.ext
      intro m
      exact Subtype.ext (congrFun htt' m)
    have : Small.{u} P := small_of_injective he
    have hB : Cardinal.mk B ≤ theta.{u} := by
      apply (Cardinal.mk_list_le_max _).trans
      apply max_le hθ
      rw [Cardinal.mk_arrow]
      simp only [Cardinal.mk_fintype, Fintype.card_fin,
        Cardinal.lift_natCast, Cardinal.lift_uzero]
      apply (Cardinal.power_le_power_right ?_).trans (Cardinal.power_nat_le hθ)
      rw [Cardinal.mk_toType]
      exact Cardinal.card_le_iff.mpr β.toOrd.prop
    have hP : Cardinal.mk (Shrink.{u} P) ≤ theta.{u} :=
      (Cardinal.mk_le_of_injective (he.comp (equivShrink P).symm.injective)).trans hB
    by_cases hβ : theta.{u}.ord ≤ (β : Ordinal.{u})
    · let f : Shrink.{u} P → L := fun σ ↦
        R β hβ ((equivShrink P).symm σ).val ((equivShrink P).symm σ).prop
      let a : Ordinal.{u} := ⨆ σ, (f σ : Ordinal.{u})
      have ha : a < lambda.{u}.ord := Ordinal.iSup_lt_of_lt_cof
        (by rw [hreg.cof_ord]; exact hP.trans_lt hlt) (fun σ ↦ (f σ).toOrd.prop)
      let a' : L := Ordinal.ToType.mk ⟨a, ha⟩
      obtain ⟨b, hb⟩ := exists_gt (max β a')
      refine ⟨b, (le_max_left _ _).trans_lt hb, ?_⟩
      intro hβ' σ hσ
      apply le_trans ?_ ((le_max_right _ _).trans_lt hb).le
      apply hcoe.le_iff_le.mp
      simpa only [a', Ordinal.ToType.toOrd, OrderIso.symm_apply_apply,
        f, Equiv.symm_apply_apply] using
        (Ordinal.le_iSup (fun σ ↦ (f σ : Ordinal.{u}))
          ((equivShrink P) ⟨σ, hσ⟩))
    · obtain ⟨b, hb⟩ := exists_gt β
      exact ⟨b, hb, fun hβ' ↦ (hβ hβ').elim⟩
  choose f hf hfR using hbound
  let D : Set L := {δ | ∀ β < δ, f β < δ}
  have hD : IsClub D := IsClub.diag (by rw [hcof]; exact hunc.ne') (fun β ↦ htail (f β))
  let θ : L := Ordinal.ToType.mk ⟨theta.{u}.ord, Cardinal.ord_lt_ord.mpr hlt⟩
  refine ⟨D ∩ Set.Ioi θ,
    (isClubIn_iff_isClub hreg.aleph0_le).mpr
      (hD.inter (by rw [hcof]; exact hunc.ne') (htail θ)), ?_⟩
  intro δ hδ
  have hθδ : theta.{u}.ord < (δ : Ordinal.{u}) := by
    have hh := hcoe hδ.2
    simpa [θ, Ordinal.ToType.toOrd] using hh
  refine ⟨hθδ, ?_, ?_⟩
  · rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨ne_of_gt (lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ theta.{u}.ord) hθδ), ?_⟩
    intro a ha
    let β : L := Ordinal.ToType.mk ⟨a, ha.trans δ.toOrd.prop⟩
    have hβδ : β < δ := hcoe.lt_iff_lt.mp (by
      simpa only [β, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using ha)
    have hh : β < f β := hf β
    have hfd : f β < δ := hδ.1 β hβδ
    have hsucc : Order.succ a ≤ (f β : Ordinal.{u}) := by
      apply Order.succ_le_of_lt
      simpa only [β, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hcoe hh
    exact hsucc.trans_lt (hcoe hfd)
  · intro β hβ σ hσ hβδ
    exact (hfR β hβ σ hσ).trans_lt (hδ.1 β hβδ)

end Paper
