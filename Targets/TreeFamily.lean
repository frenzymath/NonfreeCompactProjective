import Paper.Tree.OneStep
import Paper.Tree.CutExhaustion
import Paper.Ordinal.ClubIntersections
import Paper.Ordinal.RecursionBounds
import Paper.Ordinal.CountableCofinalSequence

/-!
# A branch with three matching restrictions at every level

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Theorem 4.12, printed page 28,
and its proof on printed page 33. The trees, stationary family, tagged sum, and cuts are
exactly those of Definitions 4.10 and 4.11.

An infinite node is represented by its sequence of triples together with its membership
proof. At each level a common ordinal length and three functions on that ordinal represent
the three short tuples. Equality to the original `ShortTuple` values retains every ordered
entry, so the type comparison uses the same slot names without any choice of reindexing.
-/

namespace Paper

universe u

/-- The stationary tree family admits a branch whose three restriction tuples match at
every level over increasing cuts, and whose comparison cuts exhaust the limiting cut.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Theorem 4.12, printed page 28,
with the complete proof on printed page 33, using Lemmas 4.16--4.18, printed pages 31--32.

The small ordered type `Cardinals.lam.ord.ToType` expresses the hypotheses `gamma < lambda`
and `b < lambda`, as well as the bound on the endpoint `delta`. Cardinal parameters in
ordinal inequalities are their initial ordinals. Each `Triple` is already strictly increasing.
The bounds on earlier triples are exactly the scalar bounds on the raw prefix `eta | n`.
In clause (ii), the three tuples are reconstructed with one length `rho < c`; their types
are compared over all named nodes in the same cut. This includes `rho = 0`.

Proof: Fix `gamma`, `b`, and `f`. Lemma 4.16 chooses simultaneously, for every admissible
input `(beta, sigma)`, three scalars `beta < a_0 < a_1 < a_2` with matching tuple lengths
and quantifier-free types over `J_gamma[beta]`, and a bound `R(beta, sigma) < lambda`
strictly above `a_2` containing every entry of all three tuples in its cut. Lemma 4.5
makes `lambda` uncountable and regular. Lemma 4.17 gives a club `C` of limit ordinals
above `theta` such that `R(beta, sigma) < delta` whenever `delta` belongs to `C` and
`beta < delta`. The strict tail above `b` is club by Example 4.7, and its intersection
with `C` is club by Lemma 4.8. Stationarity of `S_gamma` supplies an endpoint `delta`
in this intersection and in `S_gamma`. In particular `b, theta < delta`, and Lemma 4.9
gives countable cofinality of `delta`.

By Example 4.3 choose a strictly increasing sequence `c_n` below `delta` cofinal in it.
Start with the empty prefix `sigma_0` and `beta_0 = max(max(b, theta), c_0) + 1`.
This is below the limit ordinal `delta`. Inductively suppose `sigma_n` consists of `n`
successive triples, all its scalars are below `beta_n`, and `theta, c_n < beta_n < delta`.
Apply the fixed one-step choice to this input. Write its triple as `a_n` and its bound
as `R_n`. Append `a_n` to the prefix, set `nu_n = R_n + 1`, and set
`beta_(n+1) = max(nu_n, c_(n+1)) + 1`. Closure of the endpoint gives `R_n < delta`;
limitness keeps both successors below `delta`. The inequalities
`beta_n < a_(n,0) < a_(n,1) < a_(n,2) < R_n < nu_n < beta_(n+1)` preserve the
prefix bounds and the strict ordering between consecutive triples.

The compatible prefixes define a sequence of triples `eta`. Every scalar is below `delta`.
Since its level-`n` scalars exceed `beta_n > c_n` and the `c_n` are cofinal, the scalar
supremum of `eta` and the supremum of the `beta_n` are both `delta`. Its successive triples
increase and `delta` belongs to `S_gamma`, so Definition 4.10 puts the infinite node in
`I_gamma`. The prefix and current-triple inequalities prove (i) and the required chain
of bounds. Its restriction at `(n,m)` is precisely the terminal node with prefix `sigma_n`
and scalar `a_(n,m)`. The one-step choice therefore gives (ii): choose their common length
`rho` and express their ordered entries as three functions on `rho.ToType`. Their equal
types are exactly `Tree.qftpOver` equality. Their entries lie in `J_gamma[R_n]`, hence
in `J_gamma[nu_n]` by the support definition and `R_n < nu_n`.

Finally the `beta_n` are strictly increasing below `delta`, have supremum `delta`, and
`delta` belongs to `S_gamma`. Lemma 4.18 gives (iii). In detail, finite nodes in the
limiting cut have finite support, hence lie in one earlier cut. An infinite node has a
retained tag `xi != gamma` and scalar supremum in `S_xi`, at most `delta`. Disjointness
from `S_gamma` makes that supremum strictly smaller than `delta`. Cofinality puts both
the tag and all scalars below one `beta_n`, so this node also lies in an earlier cut.
The reverse inclusion follows from monotonicity of support cuts.
-/
theorem tree_family (γ b : (Cardinals.lam.{u}).ord.ToType)
    (f : (stationaryTree γ).Node → ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node) :
    ∃ (η : ℕ → Triple (Set.Iio (Cardinals.lam.{u}).ord))
      (hη : RawNode.branch η ∈ stationaryTree γ)
      (β ν : ℕ → Ordinal.{u}) (δ : (Cardinals.lam.{u}).ord.ToType),
      max (b : Ordinal.{u}) (Cardinals.theta.{u}).ord < β 0 ∧
      (∀ n : ℕ, β n < ν n ∧ ν n < β (n + 1)) ∧
      (δ : Ordinal.{u}) = sSup (Set.range β) ∧
      δ ∈ stationaryFamily γ ∧
      (∀ n : ℕ,
        (∀ j : ℕ, j < n → ∀ m : Fin 3, ((η j) m).val < β n) ∧
        (∀ m : Fin 3, β n < ((η n) m).val ∧ ((η n) m).val < ν n)) ∧
      (∀ n : ℕ,
        ∃ (ρ : Ordinal.{u}) (hρ : ρ < Cardinal.continuum.{u}.ord)
          (v : Fin 3 → ρ.ToType → (omittedStationaryTree γ).Node),
          (∀ m : Fin 3,
            f (Tree.Node.restrict (I := stationaryTree γ) ⟨RawNode.branch η, hη⟩ n m) =
              ⟨ρ, hρ, v m⟩) ∧
          (∀ m : Fin 3,
            Tree.qftpOver (v m) (omittedTreeCut γ (β n)) =
              Tree.qftpOver (v 0) (omittedTreeCut γ (β n))) ∧
          (∀ (m : Fin 3) (i : ρ.ToType), v m i ∈ omittedTreeCut γ (ν n))) ∧
      omittedTreeCut γ (δ : Ordinal.{u}) = ⋃ n : ℕ, omittedTreeCut γ (β n) := by
  classical
  obtain ⟨a, R, haR⟩ := exists_stationary_one_step γ f
  obtain ⟨C, hC, hCprop⟩ := club_recursion_bounds R
  have hreg : lambda.{u}.IsRegular := cardinal_bounds.{u}.1
  have hθ : Cardinal.aleph0 ≤ Cardinals.theta.{u} := by
    unfold Cardinals.theta
    exact Cardinal.aleph0_le_continuum.trans (Cardinal.cantor _).le
  have hlt : theta.{u} < lambda.{u} := Order.lt_succ _
  have hunc : Cardinal.aleph0 < lambda.{u} := hθ.trans_lt hlt
  have hclub : IsClub (C ∩ Set.Ioi b) := by
    have hC' : IsClub C := (isClubIn_iff_isClub hreg.aleph0_le).mp hC
    have hT' : IsClub (Set.Ioi b) :=
      (isClubIn_iff_isClub hreg.aleph0_le).mp
        (strict_tail_is_club hreg hunc b)
    have hcof : Order.cof lambda.{u}.ord.ToType = lambda.{u} := by
      let L := lambda.{u}.ord.ToType
      change Order.cof L = lambda.{u}
      rw [Ordinal.cof_toType, hreg.cof_ord]
    exact hC'.inter (by rw [hcof]; exact hunc.ne') hT'
  obtain ⟨δ, hδS, hδC, hδb⟩ := (stationaryFamily_spec.1 γ) hclub
  have hδprop := hCprop δ hδC
  have hδθ : Cardinals.theta.{u}.ord < (δ : Ordinal.{u}) := hδprop.1
  have hδlim : Order.IsSuccLimit (δ : Ordinal.{u}) := hδprop.2.1
  have hδcf : (δ : Ordinal.{u}).cof = Cardinal.aleph0 :=
    (stationaryFamily_spec.2.1 γ δ hδS).2
  obtain ⟨c, _, _, hcsup, _⟩ :=
    countable_cofinal_sequence hδcf
  let T := Triple (Set.Iio (Cardinals.lam.{u}).ord)
  let L := lambda.{u}.ord.ToType
  let toL : (δ : Ordinal.{u}).ToType → L := fun x ↦
    Ordinal.ToType.mk ⟨(x : Ordinal.{u}), by
      change (↑(Ordinal.ToType.toOrd x) : Ordinal.{u}) < lambda.{u}.ord
      exact (Ordinal.ToType.toOrd x).property.trans (Ordinal.ToType.toOrd δ).property⟩
  have toL_coe (x : (δ : Ordinal.{u}).ToType) :
      (toL x : Ordinal.{u}) = (x : Ordinal.{u}) := by
    simp only [toL, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  have toL_lt (x : (δ : Ordinal.{u}).ToType) : toL x < δ := by
    apply (Ordinal.ToType.mk (o := lambda.{u}.ord)).symm.lt_iff_lt.mp
    simp only [toL, OrderIso.symm_apply_apply]
    exact (Ordinal.ToType.toOrd x).property
  let State := {p : (δ : Ordinal.{u}).ToType × List T //
    Cardinals.theta.{u}.ord < (p.1 : Ordinal.{u}) ∧
      ∀ t ∈ p.2, ∀ m : Fin 3, (t m).val < (p.1 : Ordinal.{u})}
  have hbδ : (b : Ordinal.{u}) < (δ : Ordinal.{u}) := by
    exact (Ordinal.ToType.mk (o := Cardinals.lam.{u}.ord)).symm.strictMono hδb
  let q₀ : Ordinal.{u} :=
    max (max (b : Ordinal.{u}) Cardinals.theta.{u}.ord) (c 0 : Ordinal.{u})
  have hq₀δ : q₀ < (δ : Ordinal.{u}) := by
    apply max_lt
    · exact max_lt hbδ hδθ
    · exact (Ordinal.ToType.toOrd (c 0)).property
  have hβ₀δ : Order.succ q₀ < (δ : Ordinal.{u}) := hδlim.succ_lt hq₀δ
  let x₀ : (δ : Ordinal.{u}).ToType := Ordinal.ToType.mk ⟨Order.succ q₀, hβ₀δ⟩
  have hx₀θ : Cardinals.theta.{u}.ord < (x₀ : Ordinal.{u}) := by
    have hθq : Cardinals.theta.{u}.ord ≤ q₀ :=
      (le_max_right (b : Ordinal.{u}) Cardinals.theta.{u}.ord).trans
        (le_max_left (max (b : Ordinal.{u}) Cardinals.theta.{u}.ord) (c 0 : Ordinal.{u}))
    simpa only [x₀, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using
      hθq.trans_lt (Order.lt_succ q₀)
  let hstate₀ : State := ⟨(x₀, []), hx₀θ, by simp⟩
  let step (n : ℕ) (s : State) : T × State := by
    let x : (δ : Ordinal.{u}).ToType := s.1.1
    let σ : List T := s.1.2
    let xL : L := toL x
    have hxθ : Cardinals.theta.{u}.ord ≤ (xL : Ordinal.{u}) := by
      rw [toL_coe]
      exact s.2.1.le
    have hxσ : ∀ t ∈ σ, ∀ m : Fin 3, (t m).val < (xL : Ordinal.{u}) := by
      intro t ht m
      rw [toL_coe]
      exact s.2.2 t ht m
    have hxδ : xL < δ := toL_lt x
    let t : T := a xL hxθ σ hxσ
    let r : L := R xL hxθ σ hxσ
    have hstep :
        (xL : Ordinal.{u}) < (t 0).val ∧
          (t 2).val < (r : Ordinal.{u}) := by
      exact ⟨by
          change (xL : Ordinal.{u}) < (a xL hxθ σ hxσ 0).val
          exact (haR xL hxθ σ hxσ).1,
        by
          change ((a xL hxθ σ hxσ) 2).val < (R xL hxθ σ hxσ : Ordinal.{u})
          exact (haR xL hxθ σ hxσ).2.1⟩
    have hRδ : r < δ := hδprop.2.2 xL hxθ σ hxσ hxδ
    have hRδo : (r : Ordinal.{u}) < (δ : Ordinal.{u}) := by
      exact (Ordinal.ToType.mk (o := lambda.{u}.ord)).symm.strictMono hRδ
    have ht0t2 : (t 0).val ≤ (t 2).val := by
      change t 0 ≤ t 2
      exact t.monotone (by decide)
    have hxLr : (xL : Ordinal.{u}) < (r : Ordinal.{u}) := by
      exact lt_trans (lt_of_lt_of_le hstep.1 ht0t2) hstep.2
    have hxR : (x : Ordinal.{u}) < (r : Ordinal.{u}) := by
      calc
        (x : Ordinal.{u}) = (xL : Ordinal.{u}) := (toL_coe x).symm
        _ < (r : Ordinal.{u}) := hxLr
    have hnuδ : Order.succ (r : Ordinal.{u}) < (δ : Ordinal.{u}) :=
      hδlim.succ_lt hRδo
    have hcnextδ : (c (n + 1) : Ordinal.{u}) < (δ : Ordinal.{u}) :=
      (Ordinal.ToType.toOrd (c (n + 1))).property
    let q : Ordinal.{u} := max (Order.succ (r : Ordinal.{u})) (c (n + 1) : Ordinal.{u})
    have hqδ : q < (δ : Ordinal.{u}) := max_lt hnuδ hcnextδ
    have hnextδ : Order.succ q < (δ : Ordinal.{u}) := hδlim.succ_lt hqδ
    let xnext : (δ : Ordinal.{u}).ToType := Ordinal.ToType.mk ⟨Order.succ q, hnextδ⟩
    have hxnext : (xnext : Ordinal.{u}) = Order.succ q := by
      simp only [xnext, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    have hθnext : Cardinals.theta.{u}.ord < (xnext : Ordinal.{u}) := by
      rw [hxnext]
      have hθr : Cardinals.theta.{u}.ord < (r : Ordinal.{u}) :=
        lt_trans s.2.1 hxR
      have hθnu : Cardinals.theta.{u}.ord < Order.succ (r : Ordinal.{u}) :=
        lt_of_lt_of_le hθr (le_of_lt (Order.lt_succ _))
      have hθq : Cardinals.theta.{u}.ord < q :=
        lt_of_lt_of_le hθnu (le_max_left _ _)
      exact lt_trans hθq (Order.lt_succ _)
    have hσnext : ∀ z ∈ σ.concat t, ∀ m : Fin 3, (z m).val < (xnext : Ordinal.{u}) := by
      intro z hz m
      rw [List.concat_eq_append, List.mem_append] at hz
      rcases hz with hz | hz
      · have hz' := s.2.2 z hz m
        have hxxnext : (x : Ordinal.{u}) < (xnext : Ordinal.{u}) := by
          rw [hxnext]
          have hxrnu : (x : Ordinal.{u}) < Order.succ (r : Ordinal.{u}) :=
            lt_trans hxR (Order.lt_succ _)
          have hxrq : (x : Ordinal.{u}) < q :=
            lt_of_lt_of_le hxrnu (le_max_left _ _)
          exact lt_trans hxrq (Order.lt_succ _)
        exact hz'.trans hxxnext
      · have hzt : z = t := by simpa using hz
        subst z
        have htmr : (t m).val < (r : Ordinal.{u}) := by
          exact (show (t m).val ≤ (t 2).val from by
            change t m ≤ t 2
            exact t.monotone (Fin.le_last m)).trans_lt hstep.2
        rw [hxnext]
        have hrq : (r : Ordinal.{u}) < q :=
          lt_of_lt_of_le (Order.lt_succ _) (le_max_left _ _)
        exact lt_trans htmr (lt_trans hrq (Order.lt_succ _))
    exact (t, ⟨(xnext, σ.concat t), hθnext, hσnext⟩)
  let states : ℕ → State := Nat.rec hstate₀ (fun n s ↦ (step n s).2)
  let η : ℕ → T := fun n ↦ (step n (states n)).1
  let β : ℕ → Ordinal.{u} := fun n ↦ ((states n).1.1 : Ordinal.{u})
  let ρbound : ℕ → Ordinal.{u} := fun n ↦
    (R (toL (states n).1.1)
      (by rw [toL_coe]; exact (states n).2.1.le)
      (states n).1.2
      (by
        intro t ht m
        rw [toL_coe]
        exact (states n).2.2 t ht m) : Ordinal.{u})
  let ν : ℕ → Ordinal.{u} := fun n ↦ Order.succ (ρbound n)
  have hstate_succ (n : ℕ) : states (n + 1) = (step n (states n)).2 := by
    simp only [states]
  have hη (n : ℕ) : η n = (step n (states n)).1 := rfl
  have step_bound (n : ℕ) (s : State) :
      Order.succ (R (toL s.1.1)
        (by rw [toL_coe]; exact s.2.1.le)
        s.1.2
        (by
          intro t ht m
          rw [toL_coe]
          exact s.2.2 t ht m) : Ordinal.{u}) <
        ((step n s).2.1.1 : Ordinal.{u}) := by
    simp only [step, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
  have step_c_bound (n : ℕ) (s : State) :
      (c (n + 1) : Ordinal.{u}) < ((step n s).2.1.1 : Ordinal.{u}) := by
    simp only [step, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    exact lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  have heta (n : ℕ) :
      η n = a (toL (states n).1.1)
        (by
          rw [toL_coe]
          exact (states n).2.1.le)
        (states n).1.2
        (by
          intro t ht m
          rw [toL_coe]
          exact (states n).2.2 t ht m) := by
    rfl
  have hRbound (n : ℕ) : ρbound n < (δ : Ordinal.{u}) := by
    let x : (δ : Ordinal.{u}).ToType := (states n).1.1
    let xL : L := toL x
    have hxθ : Cardinals.theta.{u}.ord ≤ (xL : Ordinal.{u}) := by
      rw [toL_coe]
      exact (states n).2.1.le
    have hxσ : ∀ t ∈ (states n).1.2, ∀ m : Fin 3,
        (t m).val < (xL : Ordinal.{u}) := by
      intro t ht m
      rw [toL_coe]
      exact (states n).2.2 t ht m
    have hRδ : R xL hxθ (states n).1.2 hxσ < δ :=
      hδprop.2.2 xL hxθ (states n).1.2 hxσ (toL_lt x)
    exact (Ordinal.ToType.mk (o := lambda.{u}.ord)).symm.strictMono hRδ
  have hstage (n : ℕ) :
      β n < (η n 0).val ∧
      (η n 2).val < ρbound n ∧
      ∀ m : Fin 3, (η n m).val < ρbound n := by
    let x : (δ : Ordinal.{u}).ToType := (states n).1.1
    let xL : L := toL x
    have hxθ : Cardinals.theta.{u}.ord ≤ (xL : Ordinal.{u}) := by
      rw [toL_coe]
      exact (states n).2.1.le
    have hxσ : ∀ t ∈ (states n).1.2, ∀ m : Fin 3,
        (t m).val < (xL : Ordinal.{u}) := by
      intro t ht m
      rw [toL_coe]
      exact (states n).2.2 t ht m
    have hs := haR xL hxθ (states n).1.2 hxσ
    have ht0 : (xL : Ordinal.{u}) < (η n 0).val := by
      rw [heta]
      exact hs.1
    have ht2 : (η n 2).val < ρbound n := by
      rw [heta]
      exact hs.2.1
    have hβeq : β n = (xL : Ordinal.{u}) := by
      change ((states n).1.1 : Ordinal.{u}) = (xL : Ordinal.{u})
      exact (toL_coe x).symm
    constructor
    · rw [hβeq]
      exact ht0
    constructor
    · exact ht2
    · intro m
      have hmt : (η n m).val ≤ (η n 2).val := by
        rw [heta]
        change a xL hxθ (states n).1.2 hxσ m ≤
          a xL hxθ (states n).1.2 hxσ 2
        exact (a xL hxθ (states n).1.2 hxσ).monotone (Fin.le_last m)
      exact lt_of_le_of_lt hmt ht2
  have hβδ (n : ℕ) : β n < (δ : Ordinal.{u}) := by
    exact (Ordinal.ToType.toOrd (states n).1.1).property
  have hνδ (n : ℕ) : ν n < (δ : Ordinal.{u}) := by
    dsimp [ν]
    exact hδlim.succ_lt (hRbound n)
  have hchain (n : ℕ) : β n < ν n ∧ ν n < β (n + 1) := by
    constructor
    · have hη02 : (η n 0).val ≤ (η n 2).val := by
        rw [heta]
        change a (toL (states n).1.1) _ _ _ 0 ≤
          a (toL (states n).1.1) _ _ _ 2
        exact (a (toL (states n).1.1) _ _ _).monotone (by decide)
      exact lt_trans (hstage n).1
        (lt_trans (lt_of_le_of_lt hη02 (hstage n).2.1) (Order.lt_succ _))
    · have hsb := step_bound n (states n)
      change ν n < ((step n (states n)).2.1.1 : Ordinal.{u})
      simpa only [ν, ρbound] using hsb
  have hβmono (n : ℕ) : β n < β (n + 1) :=
    lt_trans (hchain n).1 (hchain n).2
  have hcβ (n : ℕ) : (c n : Ordinal.{u}) < β n := by
    cases n with
    | zero =>
        dsimp [β, states, hstate₀]
        have hcq : (c 0 : Ordinal.{u}) ≤ q₀ := by
          exact le_max_right _ _
        have hqsucc : q₀ < (x₀ : Ordinal.{u}) := by
          simp only [x₀, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
          exact Order.lt_succ _
        exact lt_of_le_of_lt hcq hqsucc
    | succ n =>
        change (c (n + 1) : Ordinal.{u}) < ((states (n + 1)).1.1 : Ordinal.{u})
        rw [hstate_succ n]
        exact step_c_bound n (states n)
  have hβsup : sSup (Set.range β) = (δ : Ordinal.{u}) := by
    rw [sSup_range]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      exact (hβδ n).le
    · rw [← hcsup]
      apply Ordinal.iSup_le
      intro n
      exact (hcβ n).le.trans
        (Ordinal.le_iSup (fun k ↦ β k) n)
  have hbranch_le : branchSup η ≤ (δ : Ordinal.{u}) := by
    rw [branchSup]
    have hne : (Set.range (fun p : ℕ × Fin 3 ↦ ((η p.1) p.2).val)).Nonempty :=
      ⟨((η 0) 0).val, ⟨(0, 0), rfl⟩⟩
    apply csSup_le hne
    rintro x ⟨⟨n, m⟩, rfl⟩
    change ((η n) m).val ≤ (δ : Ordinal.{u})
    exact (lt_of_lt_of_le (lt_trans ((hstage n).2.2 m) (Order.lt_succ _)) (hνδ n).le).le
  have hentry_branch (n : ℕ) : (c n : Ordinal.{u}) < branchSup η := by
    have hcbeta : (c n : Ordinal.{u}) < β n := hcβ n
    have heta0 : β n < (η n 0).val := (hstage n).1
    have hent : (η n 0).val ≤ branchSup η := by
      rw [branchSup, sSup_range]
      exact Ordinal.le_iSup (fun p : ℕ × Fin 3 ↦ ((η p.1) p.2).val) (n, 0)
    exact lt_of_lt_of_le (lt_trans hcbeta heta0) hent
  have hbranch_sup : branchSup η = (δ : Ordinal.{u}) := by
    apply le_antisymm hbranch_le
    rw [← hcsup]
    apply Ordinal.iSup_le
    intro n
    exact (hentry_branch n).le
  have hcross (n : ℕ) : (η n 2).val < (η (n + 1) 0).val := by
    exact lt_trans (hstage n).2.1
      (lt_trans (Order.lt_succ _) (lt_trans (hchain n).2 (hstage (n + 1)).1))
  have hηmem : RawNode.branch η ∈ stationaryTree γ := by
    apply (branch_mem_stationaryTree_iff γ η).2
    constructor
    · exact hcross
    · rw [hbranch_sup]
      exact ⟨δ, hδS, rfl⟩
  have ofFn_eta_succ (n : ℕ) :
      List.ofFn (fun j : Fin (n + 1) => η j) =
        List.ofFn (fun j : Fin n => η j) ++ [η n] := by
    rw [List.ofFn_succ_last]
    congr 1
  have hprefix (n : ℕ) : (states n).1.2 = List.ofFn (fun j : Fin n => η j) := by
    induction n with
    | zero =>
        dsimp [states, hstate₀]
        simp
    | succ n ih =>
        rw [hstate_succ n]
        change (states n).1.2.concat (step n (states n)).1 = _
        rw [ih]
        rw [ofFn_eta_succ n]
        rw [List.concat_eq_append, hη n]
  have hrestrict (n : ℕ) (m : Fin 3) :
      (Tree.Node.restrict (I := stationaryTree γ) ⟨RawNode.branch η, hηmem⟩ n m).val =
        RawNode.terminal (states n).1.2 (η n m) := by
    change RawNode.restrict (RawNode.branch η) n m = _
    simp [RawNode.restrict, hprefix n]
  have hprefix_mem (n j : ℕ) (hjn : j < n) : η j ∈ (states n).1.2 := by
    rw [hprefix n]
    apply List.mem_ofFn.mpr
    exact ⟨⟨j, hjn⟩, rfl⟩
  have hprev (n : ℕ) :
      ∀ j : ℕ, j < n → ∀ m : Fin 3, ((η j) m).val < β n := by
    intro j hj m
    change ((η j) m).val < (states n).1.1
    exact (states n).2.2 (η j) (hprefix_mem n j hj) m
  have hcurr (n : ℕ) :
      ∀ m : Fin 3, β n < ((η n) m).val ∧ ((η n) m).val < ν n := by
    intro m
    have h0m : (η n 0).val ≤ (η n m).val := by
      rw [heta]
      change a (toL (states n).1.1) _ _ _ 0 ≤
        a (toL (states n).1.1) _ _ _ m
      exact (a (toL (states n).1.1) _ _ _).monotone (Fin.zero_le m)
    constructor
    · exact lt_of_lt_of_le (hstage n).1 h0m
    · exact lt_trans ((hstage n).2.2 m) (Order.lt_succ _)
  have hstep_output (n : ℕ) :
      ∃ (ρ : Ordinal.{u}) (hρ : ρ < Cardinal.continuum.{u}.ord)
        (v : Fin 3 → ρ.ToType → (omittedStationaryTree γ).Node),
        (∀ m : Fin 3,
          f (Tree.Node.restrict (I := stationaryTree γ) ⟨RawNode.branch η, hηmem⟩ n m) =
            ⟨ρ, hρ, v m⟩) ∧
        (∀ m : Fin 3,
          Tree.qftpOver (v m) (omittedTreeCut γ (β n)) =
            Tree.qftpOver (v 0) (omittedTreeCut γ (β n))) ∧
        (∀ (m : Fin 3) (i : ρ.ToType),
          v m i ∈ omittedTreeCut γ (ν n)) := by
    let x : (δ : Ordinal.{u}).ToType := (states n).1.1
    let xL : L := toL x
    have hxθ : Cardinals.theta.{u}.ord ≤ (xL : Ordinal.{u}) := by
      rw [toL_coe]
      exact (states n).2.1.le
    have hxσ : ∀ t ∈ (states n).1.2, ∀ m : Fin 3,
        (t m).val < (xL : Ordinal.{u}) := by
      intro t ht m
      rw [toL_coe]
      exact (states n).2.2 t ht m
    obtain ⟨ρ, hρ, v, hf, hq, hcut⟩ :=
      (haR xL hxθ (states n).1.2 hxσ).2.2
    have hxLβ : (xL : Ordinal.{u}) = β n := by
      calc
        (xL : Ordinal.{u}) = (x : Ordinal.{u}) := toL_coe x
        _ = β n := rfl
    rw [hxLβ] at hq
    refine ⟨ρ, hρ, v, ?_, hq, ?_⟩
    · intro m
      have hnode : Tree.Node.restrict (I := stationaryTree γ)
          ⟨RawNode.branch η, hηmem⟩ n m =
          (⟨RawNode.terminal (states n).1.2 (η n m),
            terminal_mem_stationaryTree γ (states n).1.2 (η n m)⟩ :
            (stationaryTree γ).Node) := by
        apply Subtype.ext
        exact hrestrict n m
      rw [hnode]
      rw [heta n]
      convert hf m using 1
    · intro m i
      apply (mem_omittedTreeCut_iff γ (ν n) (v m i)).2
      intro z hz
      exact ((mem_omittedTreeCut_iff _ _ _).1 (hcut m i) z hz).trans
        (Order.lt_succ _)
  let β' : ℕ → (δ : Ordinal.{u}).ToType := fun n =>
    Ordinal.ToType.mk ⟨β n, hβδ n⟩
  have hβ'coe (n : ℕ) : (β' n : Ordinal.{u}) = β n := by
    simp [β']
  have hβ' : StrictMono β' := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply Ordinal.ToType.mk.strictMono
    exact hβmono n
  have hβ'sup : (⨆ n : ℕ, (β' n : Ordinal.{u})) =
      (δ : Ordinal.{u}) := by
    rw [show (⨆ n : ℕ, (β' n : Ordinal.{u})) = ⨆ n : ℕ, β n by
      apply iSup_congr
      intro n
      exact hβ'coe n]
    simpa [sSup_range] using hβsup
  have hδstat : (δ : Ordinal.{u}) ∈ stationarySuprema γ :=
    (mem_stationarySuprema_iff γ (δ : Ordinal.{u})).2 ⟨δ, hδS, rfl⟩
  have hexhaust := omittedTreeCut_eq_iUnion (δ := (δ : Ordinal.{u})) γ hδstat
    β' hβ' hβ'sup
  refine ⟨η, hηmem, β, ν, δ, ?_, ?_, hβsup.symm, hδS, ?_, ?_, ?_⟩
  · have hqmax : max (b : Ordinal.{u}) Cardinals.theta.{u}.ord ≤ q₀ := by
      exact le_max_left _ _
    have hqbeta : q₀ < β 0 := by
      dsimp [β, states, hstate₀]
      simp only [x₀, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
      exact Order.lt_succ q₀
    exact lt_of_le_of_lt hqmax hqbeta
  · exact hchain
  · intro n
    exact ⟨hprev n, hcurr n⟩
  · intro n
    exact hstep_output n
  · simpa only [hβ'coe] using hexhaust

end Paper
