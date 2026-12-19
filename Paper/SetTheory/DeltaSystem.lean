import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn

/-!
# Indexed uncountable delta-system lemma

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 6.17,
paragraph beginning “We want the pairwise intersections of the finite supports
to be the same finite set R”, p. 42.

The indexing is by a set of indices.  The selected indices need not have
distinct supports: repeated finite supports are retained by thinning the index
set rather than by passing to a set of supports.
-/

namespace Paper

universe u v

/-- An uncountable indexed family of finite sets has an uncountable delta-system
subfamily, with repeated supports allowed.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, proof of Lemma 6.17,
paragraph beginning “We want the pairwise intersections of the finite supports
to be the same finite set R”, p. 42.

The hypotheses say that `A` is an uncountable set of indices and every support
`S i` is finite.  The conclusion selects an uncountable subset `A'` of those
indices and a finite root `R`; for every two distinct selected indices, the
intersection of their supports is exactly `R`.  Since the construction thins
indices, it imposes no injectivity condition on `S` or on its restriction to
`A'`.

Proof: partition the index set by the natural cardinality of its finite supports.
A countable union of countable fibers cannot contain the uncountable index set,
so one cardinality occurs uncountably often.  Induct on that cardinality.  In
the successor case, if a point occurs in uncountably many supports, remove it,
apply induction, and restore it to the root.  Otherwise use Zorn's lemma to
choose a maximal indexed family of pairwise disjoint supports.  If it were
countable, the union of its supports and the indices whose supports meet that
union would be countable, so one more support could be added, contradicting
maximality.  Thus this family is uncountable and has empty root.  The proof
always selects indices, so repeated supports are allowed.
-/
theorem exists_uncountable_delta_system
    {X : Type u} {ι : Type v}
    (A : Set ι) (hA : ¬ A.Countable)
    (S : ι → Set X) (hS : ∀ i, (S i).Finite) :
    ∃ A' : Set ι, ∃ R : Set X,
      A' ⊆ A ∧ ¬ A'.Countable ∧ R.Finite ∧
        ∀ ⦃a b : ι⦄, a ∈ A' → b ∈ A' → a ≠ b → S a ∩ S b = R := by
  classical
  have hdelta : ∀ n : ℕ, ∀ T : ι → Set X, ∀ B : Set ι,
      ¬ B.Countable →
        (∀ i ∈ B, (T i).Finite ∧ (T i).ncard = n) →
          ∃ B' : Set ι, ∃ R : Set X,
            B' ⊆ B ∧ ¬ B'.Countable ∧ R.Finite ∧
              ∀ ⦃a b : ι⦄, a ∈ B' → b ∈ B' → a ≠ b →
                T a ∩ T b = R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro T B hB hT
        by_cases hzero : n = 0
        · subst n
          refine ⟨B, ∅, subset_rfl, hB, Set.finite_empty, ?_⟩
          intro a b ha hb hab
          have ha0 : T a = ∅ :=
            (Set.ncard_eq_zero (hT a ha).1).mp (hT a ha).2
          have hb0 : T b = ∅ :=
            (Set.ncard_eq_zero (hT b hb).1).mp (hT b hb).2
          simp [ha0, hb0]
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero hzero
          by_cases hpoint : ∃ x : X, ¬ ({i | i ∈ B ∧ x ∈ T i}).Countable
          · obtain ⟨x, hx⟩ := hpoint
            let Bx : Set ι := {i | i ∈ B ∧ x ∈ T i}
            have hTdiff : ∀ i ∈ Bx,
                (T i \ {x}).Finite ∧ (T i \ {x}).ncard = n' := by
              intro i hi
              have hiB : i ∈ B := hi.1
              have hxi : x ∈ T i := hi.2
              have hfin := (hT i hiB).1
              refine ⟨hfin.sdiff, ?_⟩
              have heq := Set.ncard_sdiff_singleton_add_one hxi hfin
              have hiCard := (hT i hiB).2
              omega
            obtain ⟨B', R, hB'sub, hB'unc, hRfin, hinter⟩ :=
              ih n' (Nat.lt_succ_self n') (fun i ↦ T i \ {x}) Bx hx hTdiff
            refine ⟨B', R ∪ {x}, hB'sub.trans ?_, hB'unc,
              hRfin.union (Set.finite_singleton x), ?_⟩
            · exact fun i hi ↦ hi.1
            · intro a b ha hb hab
              have haBx : a ∈ Bx := hB'sub ha
              have hbBx : b ∈ Bx := hB'sub hb
              have hxa : x ∈ T a := haBx.2
              have hxb : x ∈ T b := hbBx.2
              have hred := hinter ha hb hab
              ext y
              constructor
              · intro hy
                by_cases hyx : y = x
                · exact Or.inr hyx
                · apply Or.inl
                  have hredmem : y ∈ (T a \ {x}) ∩ (T b \ {x}) := by
                    constructor
                    · exact ⟨hy.1, by simp [hyx]⟩
                    · exact ⟨hy.2, by simp [hyx]⟩
                  rw [hred] at hredmem
                  exact hredmem
              · intro hy
                rcases hy with hy | rfl
                · have hred' : y ∈ (T a \ {x}) ∩ (T b \ {x}) := by
                    rw [hred]
                    exact hy
                  exact ⟨hred'.1.1, hred'.2.1⟩
                · exact ⟨hxa, hxb⟩
          · have hocc : ∀ x : X, ({i | i ∈ B ∧ x ∈ T i}).Countable := by
              intro x
              by_contra hx
              exact hpoint ⟨x, hx⟩
            let P : Set (Set ι) :=
              {M | M ⊆ B ∧ M.Pairwise (fun a b ↦ Disjoint (T a) (T b))}
            obtain ⟨M, hM⟩ := zorn_subset P (by
              intro c hc hchain
              refine ⟨⋃₀ c, ?_, ?_⟩
              · refine ⟨?_, ?_⟩
                · intro i hi
                  rcases Set.mem_sUnion.mp hi with ⟨m, hm, him⟩
                  exact (hc hm).1 him
                · intro a ha b hb hab
                  rcases Set.mem_sUnion.mp ha with ⟨m, hm, ham⟩
                  rcases Set.mem_sUnion.mp hb with ⟨n, hn, hbn⟩
                  rcases hchain.total hm hn with hmn | hnm
                  · exact (hc hn).2 (hmn ham) hbn hab
                  · exact (hc hm).2 ham (hnm hbn) hab
              · intro m hm
                exact Set.subset_sUnion_of_mem hm)
            have hMsub : M ⊆ B := hM.prop.1
            have hMpair := hM.prop.2
            have hMunc : ¬ M.Countable := by
              intro hMc
              let U : Set X := ⋃ i : ι, ⋃ (_ : i ∈ M), T i
              have hU : U.Countable := by
                apply Set.Countable.biUnion hMc
                intro i hi
                exact (hT i (hMsub hi)).1.countable
              let F : Set ι := M ∪ ⋃ x : X, ⋃ (_ : x ∈ U),
                {i | i ∈ B ∧ x ∈ T i}
              have hF : F.Countable := by
                apply hMc.union
                apply Set.Countable.biUnion hU
                intro x hx
                exact hocc x
              have hnot : ¬ B ⊆ F := by
                intro hsub
                exact hB (hF.mono hsub)
              obtain ⟨b, hbB, hbF⟩ := Set.not_subset.mp hnot
              have hIns : insert b M ∈ P := by
                refine ⟨Set.insert_subset hbB hMsub, hMpair.insert ?_⟩
                intro c hc hbc
                have hdis : Disjoint (T b) (T c) := by
                  rw [Set.disjoint_left]
                  intro x hxb hxc
                  apply hbF
                  apply Set.mem_union_right
                  apply Set.mem_iUnion.2
                  refine ⟨x, ?_⟩
                  apply Set.mem_iUnion.2
                  refine ⟨?_, ?_⟩
                  · apply Set.mem_iUnion.2
                    exact ⟨c, Set.mem_iUnion.2 ⟨hc, hxc⟩⟩
                  · exact ⟨hbB, hxb⟩
                exact ⟨hdis, disjoint_comm.mp hdis⟩
              have hbM : b ∈ M := hM.mem_of_prop_insert hIns
              apply hbF
              exact Set.mem_union_left _ hbM
            refine ⟨M, ∅, hMsub, hMunc, Set.finite_empty, ?_⟩
            intro a b ha hb hab
            exact Set.disjoint_iff_inter_eq_empty.mp (hMpair ha hb hab)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ ({i | i ∈ A ∧ (S i).ncard = n}).Countable := by
    by_contra hnone
    push Not at hnone
    have hc : (⋃ n : ℕ, {i | i ∈ A ∧ (S i).ncard = n}).Countable := by
      apply Set.countable_iUnion
      intro n
      exact hnone n
    have hsub : A ⊆ ⋃ n : ℕ, {i | i ∈ A ∧ (S i).ncard = n} := by
      intro i hi
      exact Set.mem_iUnion.2 ⟨(S i).ncard, hi, rfl⟩
    exact hA (hc.mono hsub)
  let B : Set ι := {i | i ∈ A ∧ (S i).ncard = n}
  obtain ⟨A', R, hA'sub, hA'unc, hRfin, hpair⟩ :=
    hdelta n S B hn (by
      intro i hi
      exact ⟨hS i, hi.2⟩)
  exact ⟨A', R, hA'sub.trans (by intro i hi; exact hi.1), hA'unc, hRfin, hpair⟩

end Paper
