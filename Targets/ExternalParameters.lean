import Targets.TreeFamily
import Paper.Tree.FiniteControl
import Paper.Tree.JointTypeFromSingletons
import Mathlib.Data.Set.Finite.Lattice

/-!
# Adjoining a fixed finite tuple of external parameters

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.19 and its proof,
printed pages 33--34. The cuts are those of Theorem 4.12, and all type records use
the ambient omitted stationary tree of Definition 4.11.

The hypothesis `hfamily` is precisely the conjunction satisfied by the witnesses in
`Paper.tree_family`. The external tuple uses `Fin k` and need not belong to any cut.
For a tuple of arbitrary ordinal length `rho`, the joint slot names are
`Fin k ⊕ rho.ToType`: the left slots retain the external tuple in its given order and
the right slots retain the other tuple in its given order. This is the ordered-sum
representation of concatenation; the fixed slot names distinguish repeated entries.
-/

namespace Paper

universe u v

/-- Along any cuts supplied by Theorem 4.12, all sufficiently late type comparisons
remain valid after adjoining a fixed finite ordered tuple of ambient nodes.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Lemma 4.19 and its proof,
printed pages 33--34; Lemma 4.14, printed pages 29--30; Proposition 3.7, printed page 14.

The parameters and hypothesis through `hfamily` state exactly that the branch, bounds,
and endpoint are witnesses for Theorem 4.12 for the given `gamma`, `b`, and `f`.
There is no membership condition on the external tuple `w`. The two compared tuples
have entries in the endpoint cut, interpreted in the ambient tree by subtype inclusion.
Their ordinal length has no bound by `c`, and its universe is independent of the label
universe. The threshold is chosen before the level, length, and compared tuples.

Proof: Put `J = J_gamma`, `K = J_gamma[delta]`, and `C_n = J_gamma[beta_n]`.
The chain of bounds and its supremum give `theta < beta_0 < delta < lambda`.
For each external slot `i < k`, apply Lemma 4.14 to `w_i` and the cut `K` to obtain
a finite list `P_i` of nodes of `K`. It controls comparisons with `w_i` for all
ordinal-length tuples in `K`, including when `w_i` itself is outside `K` or infinite.
Let `P` be the union of the sets of entries of these finitely many finite lists.
It is finite, also when entries repeat. If `k = 0`, it is empty.

Theorem 4.12(iii) states `K = union_n C_n`. For every `p` in `P`, choose a level
`n_p` with `p` in `C_(n_p)`, and take `N` to be the maximum of these finitely many
levels, or zero if `P` is empty. The sequence `beta_n` is strictly increasing by
the interleaving bounds. The support definition makes cuts monotone, so `P` is
contained in every `C_n` with `N <= n`. Equivalently, apply Mathlib's finite-subset
theorem for an inclusion-directed union of cuts, then use monotonicity for later levels.
These choices depend only on the fixed external tuple and the cuts.

Fix `n >= N`, any ordinal `rho`, and tuples `a,a'` in `K` with the same type over
`C_n`. Since every node of every list `P_i` is named in `C_n`, relabeling these
parameter names in a formula shows that `a,a'` have the same type over `P_i`.
Repeated list entries cause no problem: each occurrence is sent to the same cut-node
name. Forgetting all parameter names also gives equality of their parameter-free
types. The control property for `P_i` now gives equality of the parameter-free types
of `(w_i,a)` and `(w_i,a')` for every external slot `i`.

Consider any atomic test on the full joint tuples `(w,a)` and `(w,a')`. Each term
in the tree language starts from at most one slot, because only the root and unary
restrictions are function symbols. Each atomic test has at most two terms, hence
at most two starting slots, by Proposition 3.7. If its slots are all external, the
answers are identical since `w` is fixed. If all are from `a`, their answers agree
by the parameter-free comparison just obtained. Otherwise there is exactly one
external slot `i` and a slot of `a`; relabel the external name to the unique first
slot in the comparison `(w_i,a)` versus `(w_i,a')`. That comparison gives the same
answer, preserving all restrictions and the order of the atomic arguments. Root
terms add no slot. These cases also cover equality and tests with no starting slot.
All atomic answers therefore agree. Induction through finite Boolean combinations,
or Proposition 3.7, gives equality of the full quantifier-free records. No step uses
a bound on `rho`; the same threshold works for every level and pair in the conclusion.
-/
theorem adjoin_fixed_external_parameters
    (γ b : (Cardinals.lam.{u}).ord.ToType)
    (f : (stationaryTree γ).Node → ShortTuple.{u, u + 1} (omittedStationaryTree γ).Node)
    (η : ℕ → Triple (Set.Iio (Cardinals.lam.{u}).ord))
    (hη : RawNode.branch η ∈ stationaryTree γ)
    (β ν : ℕ → Ordinal.{u}) (δ : (Cardinals.lam.{u}).ord.ToType)
    (hfamily :
      max (b : Ordinal.{u}) (Cardinals.theta.{u}).ord < β 0 ∧
      (∀ n : ℕ, β n < ν n ∧ ν n < β (n + 1)) ∧
      (δ : Ordinal.{u}) = sSup (Set.range β) ∧
      δ ∈ stationaryFamily γ ∧
      (∀ n : ℕ,
        (∀ j : ℕ, j < n → ∀ m : Fin 3, ((η j) m).val < β n) ∧
        (∀ m : Fin 3, β n < ((η n) m).val ∧ ((η n) m).val < ν n)) ∧
      (∀ n : ℕ,
        ∃ (ρ : Ordinal.{u}) (hρ : ρ < Cardinal.continuum.{u}.ord)
          (t : Fin 3 → ρ.ToType → (omittedStationaryTree γ).Node),
          (∀ m : Fin 3,
            f (Tree.Node.restrict (I := stationaryTree γ) ⟨RawNode.branch η, hη⟩ n m) =
              ⟨ρ, hρ, t m⟩) ∧
          (∀ m : Fin 3,
            Tree.qftpOver (t m) (omittedTreeCut γ (β n)) =
              Tree.qftpOver (t 0) (omittedTreeCut γ (β n))) ∧
          (∀ (m : Fin 3) (i : ρ.ToType), t m i ∈ omittedTreeCut γ (ν n))) ∧
      omittedTreeCut γ (δ : Ordinal.{u}) = ⋃ n : ℕ, omittedTreeCut γ (β n))
    (k : ℕ) (w : Fin k → (omittedStationaryTree γ).Node) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (ρ : Ordinal.{v})
      (a a' : ρ.ToType → omittedTreeCut γ (δ : Ordinal.{u})),
      Tree.qftpOver (fun i ↦ (a i).val) (omittedTreeCut γ (β n)) =
        Tree.qftpOver (fun i ↦ (a' i).val) (omittedTreeCut γ (β n)) →
      Tree.qftp (Sum.elim w (fun i ↦ (a i).val)) =
        Tree.qftp (Sum.elim w (fun i ↦ (a' i).val)) := by
  classical
  rcases hfamily with ⟨hstart, hchain, hsup, _, _, _, hexhaust⟩
  let J := omittedStationaryTree γ
  let C : ℕ → Set J.Node := fun n ↦ omittedTreeCut γ (β n)
  have hβ : Monotone β :=
    (strictMono_nat_of_lt_succ (fun n ↦ (hchain n).1.trans (hchain n).2)).monotone
  have hC : Monotone C := by
    intro n m hnm z hz t ht
    exact (hz ht).trans_le (hβ hnm)
  have hβ₀ : β 0 ≤ (δ : Ordinal.{u}) := by
    rw [hsup]
    exact le_csSup Ordinal.bddAbove_of_small ⟨0, rfl⟩
  have hθ : (Cardinals.theta.{u}).ord ≤ (δ : Ordinal.{u}) :=
    ((le_max_right (b : Ordinal.{u}) _).trans hstart.le).trans hβ₀
  have hδ : (δ : Ordinal.{u}) ≤ (Cardinals.lam.{u}).ord :=
    (Ordinal.ToType.toOrd δ).property.le
  have control := (omittedTree_finite_control.{u, v} γ (δ : Ordinal.{u}) hθ hδ).1
  choose P hP using fun i : Fin k ↦ control (w i)
  let Q : Fin k → List J.Node := fun i ↦ (P i).map (fun p ↦ p.val)
  let s : Finset J.Node := Finset.univ.biUnion (fun i : Fin k ↦ (Q i).toFinset)
  have hcover : (s : Set J.Node) ⊆ ⋃ n, C n := by
    intro z hz
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    have hzQ : z ∈ Q i := List.mem_toFinset.mp hzi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hzQ
    exact (Set.ext_iff.mp hexhaust p.val).mp p.property
  have hdir : Directed (· ⊆ ·) C := fun i j ↦
    ⟨max i j, hC (le_max_left _ _), hC (le_max_right _ _)⟩
  obtain ⟨N, hN⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hcover
  refine ⟨N, ?_⟩
  intro n hNn ρ a a' htypes
  let params : omittedTreeCut γ (β n) → J.Node := fun p ↦ p.val
  have hparam (i : Fin k) (j : Fin (Q i).length) : (Q i).get j ∈ C n := by
    apply hC hNn
    apply hN
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.get_mem _ _)⟩
  let names (i : Fin k) : Fin (Q i).length → omittedTreeCut γ (β n) :=
    fun j ↦ ⟨(Q i).get j, hparam i j⟩
  have hlist (i : Fin k) :
      Tree.qftpOverList (fun j ↦ (a j).val) (Q i) =
        Tree.qftpOverList (fun j ↦ (a' j).val) (Q i) :=
    Tree.qftpWith_pullback_names params params (fun j ↦ (a j).val)
      (fun j ↦ (a' j).val) id (names i) htypes
  have hzero := Tree.qftpWith_pullback_names params params (fun j ↦ (a j).val)
    (fun j ↦ (a' j).val) id (fun e : Empty ↦ e.elim) htypes
  have hempty : params ∘ (fun e : Empty ↦ e.elim) = (fun e : Empty ↦ e.elim) := by
    funext e
    exact e.elim
  rw [hempty, Function.comp_id, Function.comp_id] at hzero
  exact Tree.qftp_sum_of_singletons w (fun j ↦ (a j).val) (fun j ↦ (a' j).val)
    hzero (fun i ↦ hP i ρ a a' (hlist i))

end Paper
