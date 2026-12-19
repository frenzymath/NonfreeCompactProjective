import Paper.Tree.TupleTypeCount
import Paper.Tree.SmallFamilyCutBound
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# One step of the stationary branch construction

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.16 and its proof,
printed page 31. Fix `gamma` and an arbitrary map from `I_gamma` to short tuples
of nodes of `J_gamma`. The triple-selection rule and the bound rule are chosen
simultaneously on every admissible input. Their input convention agrees with
Lemma 4.17: a bound at least `theta` and a finite list whose scalars are below it.

The existing `Triple` enforces strict increase within the selected triple. No
increase between successive triples of the input list is assumed. Common tuple
length is expressed by equality with three `ShortTuple.mk` values having exactly
the same ordinal length and slot type; quantifier-free types therefore compare
the same variable names without casts or heterogeneous equality.
-/

namespace Paper

universe u

/-- For an arbitrary short-tuple map from `I_gamma` to `J_gamma`, simultaneously
choose three scalars and a bounding cut at every admissible finite recursion input.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.16, printed page 31,
with the fixed `gamma` and `f` and the input convention immediately preceding it.
The scalars within each input triple increase, but different input triples have
no ordering requirement. The output triple is an order embedding, so its entries
satisfy `a_0 < a_1 < a_2`. Together with the displayed inequalities this gives
`beta < a_0 < a_1 < a_2 < R(beta,sigma) < lambda`. The upper bound on `R` is
intrinsic to its `lambda.ord.ToType` codomain. All three images have one ordinal
length below the continuum, agree in quantifier-free type over `J_gamma[beta]`,
and have every entry in `J_gamma[R(beta,sigma)]`.

Proof: For each scalar `a` strictly between `beta` and `lambda`, the terminal
node with preceding triples `sigma` and last scalar `a` belongs to `I_gamma`,
because every finite terminal node belongs to that tree. Color `a` by the pair
consisting of the ordinal length of its image under `f` and that image's
quantifier-free type over `J_gamma[beta]`. There are `lambda` candidates: the
removed initial segment `beta + 1` has cardinality at most `theta`, and two
sets of cardinality at most `theta` cannot have union of cardinality `lambda`.
Lemma 4.15 gives at most `theta` colors, counting tuples from the whole tree
`J_gamma` over the indicated cut. If every color occurred at most twice there
would be at most `2 * theta = theta` candidates. Some color therefore occurs
at least three times. Sort three such scalars into increasing order; their
images have one ordinal length `rho < c` and identical quantifier-free types
over the cut, with their original entries indexed by `rho.ToType`.

Every node of `J_gamma` has countable support, consisting of its tag and its
unshifted scalar labels, and every support element lies below `lambda`. The
union of the supports of the entries of the three chosen tuples has cardinality
at most `3 * c * aleph0 = c < lambda`. Adjoin the third chosen scalar. By
regularity of `lambda` (Lemma 4.5), the supremum of this set is below `lambda`.
Its ordinal successor is still below `lambda`, because an infinite initial
ordinal is a limit ordinal. Take that successor as `R(beta,sigma)`. It is
strictly above the third scalar and every support element, so the defining
support criterion for the cut puts every entry of all three tuples in that cut.
Finally choose these witnesses for all admissible inputs, using classical
choice (or the lexicographically least eligible scalar triple as in the source).
The witnesses provide the two functions in the conclusion; choice of the
common length and the three entry functions is retained pointwise.
-/
theorem exists_stationary_one_step
    (γ : (Cardinals.lam.{u}).ord.ToType)
    (f : (stationaryTree γ).Node → ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node) :
    ∃ (a : (β : lambda.{u}.ord.ToType) → theta.{u}.ord ≤ (β : Ordinal.{u}) →
        (σ : List (Triple (Set.Iio lambda.{u}.ord))) →
        (∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})) →
        Triple (Set.Iio lambda.{u}.ord))
      (R : (β : lambda.{u}.ord.ToType) → theta.{u}.ord ≤ (β : Ordinal.{u}) →
        (σ : List (Triple (Set.Iio lambda.{u}.ord))) →
        (∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})) →
        lambda.{u}.ord.ToType),
      ∀ (β : lambda.{u}.ord.ToType) (hβ : theta.{u}.ord ≤ (β : Ordinal.{u}))
        (σ : List (Triple (Set.Iio lambda.{u}.ord)))
        (hσ : ∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})),
        let t := a β hβ σ hσ
        let r := R β hβ σ hσ
        (β : Ordinal.{u}) < (t 0).val ∧
        (t 2).val < (r : Ordinal.{u}) ∧
        ∃ (ρ : Ordinal.{u}) (hρ : ρ < Cardinal.continuum.{u}.ord)
          (v : Fin 3 → ρ.ToType → (omittedStationaryTree γ).Node),
          (∀ m : Fin 3,
            f ⟨RawNode.terminal σ (t m), terminal_mem_stationaryTree γ σ (t m)⟩ =
              ShortTuple.mk ρ hρ (v m)) ∧
          (∀ m : Fin 3,
            Tree.qftpOver (v m) (omittedTreeCut γ (β : Ordinal.{u})) =
              Tree.qftpOver (v 0) (omittedTreeCut γ (β : Ordinal.{u}))) ∧
          (∀ (m : Fin 3) (i : ρ.ToType),
            v m i ∈ omittedTreeCut γ (r : Ordinal.{u})) := by
  classical
  have hlocal : ∀ (β : lambda.{u}.ord.ToType)
      (hβ : theta.{u}.ord ≤ (β : Ordinal.{u}))
      (σ : List (Triple (Set.Iio lambda.{u}.ord)))
      (_hσ : ∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (β : Ordinal.{u})),
      ∃ (t : Triple (Set.Iio lambda.{u}.ord)) (r : lambda.{u}.ord.ToType),
        (β : Ordinal.{u}) < (t 0).val ∧ (t 2).val < (r : Ordinal.{u}) ∧
        ∃ (ρ : Ordinal.{u}) (hρ : ρ < Cardinal.continuum.{u}.ord)
          (v : Fin 3 → ρ.ToType → (omittedStationaryTree γ).Node),
          (∀ m : Fin 3,
            f ⟨RawNode.terminal σ (t m), terminal_mem_stationaryTree γ σ (t m)⟩ =
              ShortTuple.mk ρ hρ (v m)) ∧
          (∀ m : Fin 3,
            Tree.qftpOver (v m) (omittedTreeCut γ (β : Ordinal.{u})) =
              Tree.qftpOver (v 0) (omittedTreeCut γ (β : Ordinal.{u}))) ∧
          (∀ (m : Fin 3) (i : ρ.ToType),
            v m i ∈ omittedTreeCut γ (r : Ordinal.{u})) := by
    intro β hβ σ _hσ
    let J := omittedStationaryTree γ
    let K : Set J.Node := omittedTreeCut γ (β : Ordinal.{u})
    let L := lambda.{u}.ord.ToType
    let node : L → (stationaryTree γ).Node := fun x ↦
      ⟨RawNode.terminal σ ⟨(x : Ordinal.{u}), x.toOrd.prop⟩,
        terminal_mem_stationaryTree γ σ ⟨(x : Ordinal.{u}), x.toOrd.prop⟩⟩
    let out : L → ShortTuple.{u, u + 1} J.Node := fun x ↦ f (node x)
    let col : L → (Σ ρ : Ordinal.{u}, Tree.QFType ρ.ToType K) := fun x ↦
      ⟨(out x).length, Tree.qftpOver (out x).entries K⟩
    have hrange : Set.range col ⊆ Set.range (fun a : ShortTuple.{u, u + 1} J.Node ↦
        (⟨a.length, Tree.qftpOver a.entries K⟩ : Σ ρ : Ordinal.{u}, Tree.QFType ρ.ToType K)) := by
      rintro y ⟨x, rfl⟩
      exact ⟨out x, rfl⟩
    have hmono : Cardinal.mk (Set.range col) ≤
        Cardinal.mk (Set.range (fun a : ShortTuple.{u, u + 1} J.Node ↦
        (⟨a.length, Tree.qftpOver a.entries K⟩ : Σ ρ : Ordinal.{u}, Tree.QFType ρ.ToType K))) := by
      exact Cardinal.mk_subtype_mono (fun y hy ↦ hrange hy)
    have hcol : Cardinal.mk (Set.range col) ≤ Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := by
      exact hmono.trans (by
        change Cardinal.mk (Set.range (fun a : ShortTuple.{u, u + 1} J.Node ↦
          (⟨a.length, Tree.qftpOver a.entries K⟩ : Σ ρ : Ordinal.{u}, Tree.QFType ρ.ToType K))) ≤ _
        simpa [J, K] using (omittedTree_shortTuple_type_count γ (β : Ordinal.{u}) hβ β.toOrd.prop))
    have htheta_lt : Cardinals.theta.{u} < Cardinals.lam.{u} := Order.lt_succ _
    let D := ULift.{u + 1} L
    let C := Set.range col
    let Low := {x : L // x ≤ β}
    let Low' := ULift.{u + 1} Low
    have hβ1 : (β : Ordinal.{u}) + 1 < (Cardinals.lam.{u}).ord := by
      exact (Cardinal.isSuccLimit_ord (show Cardinal.aleph0 ≤ Cardinals.lam.{u} from
        (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le).trans
          (Order.le_succ _))).add_one_lt β.toOrd.prop
    have hLow : Cardinal.mk Low ≤ Cardinals.theta.{u} := by
      have hmonoLow : Cardinal.mk Low ≤ Cardinal.mk ((β : Ordinal.{u}) + 1).ToType := by
        let e : Low → ((β : Ordinal.{u}) + 1).ToType := fun x ↦
          Ordinal.ToType.mk ⟨(x.1.toOrd : Ordinal.{u}), by
            have hmkx : Ordinal.ToType.mk (o := lambda.{u}.ord) x.1.toOrd = x.1 :=
              (Ordinal.ToType.mk (o := lambda.{u}.ord)).apply_symm_apply x.1
            have hmkβ : Ordinal.ToType.mk (o := lambda.{u}.ord) β.toOrd = β :=
              (Ordinal.ToType.mk (o := lambda.{u}.ord)).apply_symm_apply β
            have hxord : (x.1.toOrd : Ordinal.{u}) ≤ (β.toOrd : Ordinal.{u}) := by
              apply (Ordinal.ToType.mk (o := lambda.{u}.ord)).le_iff_le.mp
              rw [hmkx, hmkβ]
              exact x.property
            exact hxord.trans_lt (lt_add_one _)⟩
        apply Cardinal.mk_le_of_injective (f := e)
        intro x y hxy
        have hto : x.1.toOrd = y.1.toOrd := by
          apply Subtype.ext
          simpa [e] using (congrArg (fun z : ((β : Ordinal.{u}) + 1).ToType ↦
            (z.toOrd : Ordinal.{u})) hxy)
        have hmkx : Ordinal.ToType.mk (o := lambda.{u}.ord) x.1.toOrd = x.1 :=
          (Ordinal.ToType.mk (o := lambda.{u}.ord)).apply_symm_apply x.1
        have hmky : Ordinal.ToType.mk (o := lambda.{u}.ord) y.1.toOrd = y.1 :=
          (Ordinal.ToType.mk (o := lambda.{u}.ord)).apply_symm_apply y.1
        apply Subtype.ext
        rw [← hmkx, ← hmky]
        exact congrArg (Ordinal.ToType.mk (o := lambda.{u}.ord)) hto
      apply hmonoLow.trans
      rw [Cardinal.mk_toType]
      exact Cardinal.card_le_iff.mpr hβ1
    have hLow' : Cardinal.mk Low' ≤ Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := by
      change Cardinal.mk (ULift.{u + 1} Low) ≤ Cardinal.lift.{u + 1} (Cardinals.theta.{u})
      simpa using (show Cardinal.lift.{u + 1} (Cardinal.mk Low) ≤
          Cardinal.lift.{u + 1} (Cardinals.theta.{u}) from Cardinal.lift_le.mpr hLow)
    let C' := C ⊕ Low'
    have hC' : Cardinal.mk C' ≤ Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := by
      rw [Cardinal.mk_sum]
      have hcol' : Cardinal.lift.{u + 1, u + 1} (Cardinal.mk C) ≤
          Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := by
        simpa only [Cardinal.lift_id] using hcol
      have hLow'' : Cardinal.lift.{u + 1, u + 1} (Cardinal.mk Low') ≤
          Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := by
        simpa only [Cardinal.lift_id] using hLow'
      calc
        Cardinal.lift.{u + 1, u + 1} (Cardinal.mk C) +
            Cardinal.lift.{u + 1, u + 1} (Cardinal.mk Low') ≤
            Cardinal.lift.{u + 1} (Cardinals.theta.{u}) +
              Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := add_le_add hcol' hLow''
        _ = max (Cardinal.lift.{u + 1} (Cardinals.theta.{u}))
            (Cardinal.lift.{u + 1} (Cardinals.theta.{u})) := Cardinal.add_eq_max
              (Cardinal.aleph0_le_lift.mpr
                (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le))
        _ = Cardinal.lift.{u + 1} (Cardinals.theta.{u}) := max_self _
    let phi : D → C' := fun x ↦
      if hx : x.down ≤ β then
        Sum.inr (ULift.up ⟨x.down, hx⟩)
      else
        Sum.inl ⟨col x.down, ⟨x.down, rfl⟩⟩
    have hD : Cardinal.mk D = Cardinal.lift.{u + 1} (Cardinal.mk L) := by
      simp [D]
    have hL : Cardinal.mk L = Cardinals.lam.{u} := by
      exact Cardinal.mk_ord_toType _
    have hphi : Cardinal.mk C' < Cardinal.mk D := by
      rw [hD, hL]
      exact hC'.trans_lt (Cardinal.lift_lt.mpr htheta_lt)
    have hInfinite : Infinite D := by
      rw [Cardinal.infinite_iff, hD, hL]
      rw [Cardinal.aleph0_le_lift]
      exact (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le).trans
        (Order.le_succ _)
    have : Infinite D := hInfinite
    obtain ⟨c, hc⟩ := Cardinal.exists_infinite_fiber phi hphi
    have hcinl : ∃ c₀ : C, c = Sum.inl c₀ := by
      cases c with
      | inl c₀ => exact ⟨c₀, rfl⟩
      | inr d₀ =>
        exfalso
        apply (Set.infinite_coe_iff.mp hc)
        have hsub : phi ⁻¹' {Sum.inr d₀} ⊆ ({ULift.up d₀.down.val} : Set D) := by
          intro x hx
          refine Set.mem_singleton_iff.mpr ?_
          have hxeq : phi x = Sum.inr d₀ := Set.mem_singleton_iff.mp hx
          have hle : x.down ≤ β := by
            by_contra hnot
            simp [phi, hnot] at hxeq
          have hxeq' : (ULift.up ⟨x.down, hle⟩ : Low') = d₀ := by
            apply Sum.inr.inj
            simpa only [phi, dite_eq_left hle] using hxeq
          apply ULift.ext
          exact congrArg (fun z ↦ z.down.val) hxeq'
        exact (Set.finite_singleton (ULift.up d₀.down.val)).subset hsub
    obtain ⟨c₀, rfl⟩ := hcinl
    have hc' : Infinite (phi ⁻¹' {Sum.inl c₀}) := hc
    obtain ⟨s, hs, hs3⟩ := (Set.infinite_coe_iff.mp hc').exists_subset_card_eq 3
    let l := s.sort (fun a b ↦ a ≤ b)
    have hlen : l.length = 3 := by
      simpa [l] using (Finset.length_sort (s := s) (fun a b ↦ a ≤ b)).trans hs3
    let x : Fin 3 → D := fun i ↦ l.get (Fin.cast hlen.symm i)
    have hxstrict : StrictMono x := by
      intro i j hij
      apply (Finset.sortedLT_sort s).strictMono_get
      apply Fin.mk_lt_mk.mpr
      simpa using hij
    have hxin : ∀ i : Fin 3, x i ∈ s := by
      intro i
      apply (Finset.mem_sort (fun a b ↦ a ≤ b)).mp
      exact l.get_mem (Fin.cast hlen.symm i)
    have hxc : ∀ i : Fin 3, phi (x i) = Sum.inl c₀ := by
      intro i
      exact Set.mem_singleton_iff.mp (hs (hxin i))
    let y : Fin 3 → L := fun i ↦ (x i).down
    have hystrict : StrictMono y := by
      intro i j hij
      exact hxstrict hij
    let t : Triple (Set.Iio lambda.{u}.ord) :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(y i : Ordinal.{u}), (y i).toOrd.prop⟩) (by
        intro i j hij
        exact hystrict hij)
    have hyβ : ∀ i : Fin 3, (β : Ordinal.{u}) < (y i : Ordinal.{u}) := by
      intro i
      have hnot : ¬ ((x i).down ≤ β) := by
        intro hle
        have heq := hxc i
        simp [phi, hle] at heq
      have hlt : β < (x i).down := lt_of_not_ge hnot
      have hmkx : Ordinal.ToType.mk (o := lambda.{u}.ord) (x i).down.toOrd = (x i).down :=
        (Ordinal.ToType.mk (o := lambda.{u}.ord)).apply_symm_apply (x i).down
      have hmkβ : Ordinal.ToType.mk (o := lambda.{u}.ord) β.toOrd = β :=
        (Ordinal.ToType.mk (o := lambda.{u}.ord)).apply_symm_apply β
      have hlt' : Ordinal.ToType.mk (o := lambda.{u}.ord) β.toOrd <
          Ordinal.ToType.mk (o := lambda.{u}.ord) (x i).down.toOrd := by
        rw [hmkβ, hmkx]
        exact hlt
      exact (Ordinal.ToType.mk (o := lambda.{u}.ord)).lt_iff_lt.mp hlt'
    have hcolor : ∀ i : Fin 3, col (y i) = c₀.val := by
      intro i
      have hnot : ¬ (x i).down ≤ β := by
        intro hle
        have heq := hxc i
        simp only [phi, dite_eq_left hle] at heq
        cases heq
      have heq := hxc i
      have hsub : (⟨col (y i), ⟨y i, rfl⟩⟩ : C) = c₀ := by
        apply Sum.inl.inj
        simpa only [phi, dite_eq_right hnot, y] using heq
      exact congrArg Subtype.val hsub
    have hsame : ∀ i : Fin 3, col (y i) = col (y 0) :=
      fun i ↦ (hcolor i).trans (hcolor 0).symm
    let ρ := (out (y 0)).length
    have hρ : ρ < Cardinal.continuum.{u}.ord := (out (y 0)).length_lt
    have hnormalized : ∀ i : Fin 3, ∃ v : ρ.ToType → J.Node,
        out (y i) = ShortTuple.mk ρ hρ v ∧
        Tree.qftpOver v K = Tree.qftpOver (out (y 0)).entries K := by
      intro i
      have hsig := hsame i
      change (⟨(out (y i)).length, Tree.qftpOver (out (y i)).entries K⟩ :
        Σ ρ : Ordinal.{u}, Tree.QFType ρ.ToType K) =
        ⟨(out (y 0)).length, Tree.qftpOver (out (y 0)).entries K⟩ at hsig
      cases ha : out (y i) with
      | mk len hlen entries =>
        rw [ha] at hsig
        have hlen' : len = ρ := congrArg Sigma.fst hsig
        subst len
        refine ⟨entries, rfl, ?_⟩
        exact eq_of_heq (Sigma.mk.inj hsig).2
    choose v hv htype using hnormalized
    have hρcard : Cardinal.mk ρ.ToType ≤ Cardinal.continuum.{u} := by
      rw [Cardinal.mk_toType]
      exact (Cardinal.lt_ord.mp hρ).le
    have hidx : Cardinal.mk (Fin 3 × ρ.ToType) < Cardinals.lam.{u} := by
      rw [Cardinal.mk_prod, Cardinal.mk_fin]
      have h3 : ((3 : ℕ) : Cardinal.{u}) ≤ Cardinal.continuum.{u} :=
        Cardinal.natCast_le_aleph0.trans Cardinal.aleph0_le_continuum
      have hprod : ((3 : ℕ) : Cardinal.{u}) * Cardinal.mk ρ.ToType ≤
          Cardinal.continuum.{u} :=
        (mul_le_mul' h3 hρcard).trans_eq (Cardinal.mul_eq_self Cardinal.aleph0_le_continuum)
      simpa only [Cardinal.lift_id', Cardinal.lift_natCast] using
        hprod.trans_lt (by
          simpa [Cardinals.lam, Cardinals.theta] using
            (Cardinal.cantor Cardinal.continuum).trans (Order.lt_succ Cardinals.theta))
    obtain ⟨r, hr, hcut⟩ := omittedTree_small_family_cut_bound γ hidx
      (fun p : Fin 3 × ρ.ToType ↦ v p.1 p.2) (t 2)
    refine ⟨t, r, (by simpa [t, y] using hyβ 0), hr, ρ, hρ, v, ?_, ?_, ?_⟩
    · intro m
      exact hv m
    · intro m
      exact (htype m).trans (htype 0).symm
    · intro m i
      exact hcut (m, i)
  choose a R h using hlocal
  exact ⟨a, R, h⟩

end Paper
