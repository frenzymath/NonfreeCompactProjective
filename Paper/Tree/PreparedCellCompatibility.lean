import Paper.Tree.PreparedCells
import Paper.Tree.CellTest
import Paper.Tree.BranchRestrictionData

/-!
# Compatibility of prepared cells

Source: the two-cell argument in Lemma 6.17,
`literature/nonfree_tree_algebra_lecture.pdf`, pp. 41–42.
-/

namespace Paper

universe u

/-- Positive cells prepared at the same cutoff are compatible when their signs
agree on their common support.

Source: the compatibility argument in Lemma 6.17, pp. 41–42 of
`literature/nonfree_tree_algebra_lecture.pdf`.

Proof: Put `P=P₀∪P₁`, `N=N₀∪N₁`, and `Sⱼ=Pⱼ∪Nⱼ`. Agreement on the
intersection and the original disjointness imply `Disjoint P N`. Finite meet
identities give `c(P,N)=c(P₀,N₀) ⊓ c(P₁,N₁)`, and the explicit forced-set
formula gives `T(P)=T(P₀)∪T(P₁)`.

In either original forced set, a branch already belongs to its positive set,
because all added restrictions are finite. A finite forced node of length at
most `k` also belongs to the positive set: if it is an added zeroth restriction,
its level is below `k`, so preparation puts it in the support; the original cell
test excludes a negative sign there. Every negative node is either a branch or
has length at most `k`. If it lay in the other forced set, this observation
would put it in the other positive set, contradicting sign agreement. Thus `N`
avoids `T(P)`.

For the second cell test take a branch `η∈Pⱼ` and a level `i`. When `i<k`, its
first and second restrictions belong to `Sⱼ`. If such a restriction lies in the
other forced set, its length bound makes it positive there; agreement then
makes it positive in `Sⱼ`. Thus both restrictions in `T(P)` would already lie
in `T(Pⱼ)`, contradicting the original cell test.

When `k≤i`, both restrictions have length `i+1>k` and belong to neither support.
A witness for their forced-set membership must therefore be a zeroth
restriction of a positive branch `ζ`. Equality of the terminal nodes forces
the same restriction level `i` and the same raw prefix of length `i`, hence the
same prefix of length `k`. If `ζ∈Pⱼ`, prefix separation in `Sⱼ` forces `ζ=η`,
contradicting distinct scalar choices 0 and 1 or 2. Each witness must therefore
come from the other positive set. Its prefix separation forces the witnesses
for the first and second restrictions to be the same branch. Their zeroth
restrictions would then be equal, contradicting distinct scalar choices 1 and
2 for `η`. This proves the second cell test at all levels, including `i=k`.
Lemma 3.14 now makes `c(P,N)` and hence the required meet nonzero. -/
theorem Tree.preparedCells_inf_ne_bot {L : Set (Ordinal.{u})} (I : Tree L)
    {P₀ N₀ P₁ N₁ : Finset I.Node} {k : ℕ}
    (h₀ : I.IsPrepared P₀ N₀ k) (h₁ : I.IsPrepared P₁ N₁ k)
    (hc₀ : I.signedCell P₀ N₀ ≠ ⊥) (hc₁ : I.signedCell P₁ N₁ ≠ ⊥)
    (hagree : ∀ z, z ∈ I.cellSupport P₀ N₀ → z ∈ I.cellSupport P₁ N₁ →
      (z ∈ P₀ ↔ z ∈ P₁)) :
    I.signedCell P₀ N₀ ⊓ I.signedCell P₁ N₁ ≠ ⊥ := by
  classical
  have hforced (P Q : Finset I.Node) :
      I.forcedSet (P ∪ Q) = I.forcedSet P ∪ I.forcedSet Q := by
    ext z
    simp only [Tree.forcedSet, Set.mem_union, Finset.mem_coe, Finset.mem_union,
      Set.mem_ofPred_eq]
    aesop
  have hshape {P N : Finset I.Node} (hp : I.IsPrepared P N k)
      (z : I.Node) (hz : z ∈ I.cellSupport P N) :
      z.length ≤ (k : Ordinal.{u}) ∨ z.length = Ordinal.omega0 := by
    have hcases : z.length < Ordinal.omega0 ∨ z.length = Ordinal.omega0 := by
      rcases z with ⟨z, hz⟩
      cases z with
      | root => exact Or.inl Ordinal.omega0_pos
      | terminal ts a => exact Or.inl (Ordinal.natCast_lt_omega0 _)
      | branch ts => exact Or.inr rfl
    exact hcases.imp (hp.2.2.1 z hz) id
  have hshort {P N : Finset I.Node} (hp : I.IsPrepared P N k)
      (hc : I.signedCell P N ≠ ⊥) (z : I.Node)
      (hz : z ∈ I.forcedSet P)
      (hlen : z.length ≤ (k : Ordinal.{u}) ∨ z.length = Ordinal.omega0) : z ∈ P := by
    rcases hz with hz | ⟨η, hη, hηbranch, i, rfl⟩
    · exact hz
    · have hdata := I.branch_restriction_data η hηbranch
      have hi : i < k := by
        rcases hlen with hlen | hlen
        · rw [hdata.1 i 0] at hlen
          have hinat : i + 1 ≤ k := by exact_mod_cast hlen
          omega
        · exact (ne_of_lt (Ordinal.natCast_lt_omega0 (i + 1))
            ((hdata.1 i 0).symm.trans hlen)).elim
      have hsup := hp.2.2.2.2 η (Finset.mem_union_left N hη) hηbranch i hi 0
      rcases Finset.mem_union.mp hsup with hpos | hneg
      · exact hpos
      · exact ((I.cell_nonzero_iff P N hp.1).mp hc).1 _ hneg
          (Or.inr ⟨η, hη, hηbranch, i, rfl⟩) |>.elim
  have hdis : Disjoint (P₀ ∪ P₁) (N₀ ∪ N₁) := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzN
    rcases Finset.mem_union.mp hzP with hp | hp <;>
      rcases Finset.mem_union.mp hzN with hn | hn
    · exact Finset.disjoint_left.mp h₀.1 hp hn
    · have hp' := (hagree z (Finset.mem_union_left _ hp)
        (Finset.mem_union_right _ hn)).mp hp
      exact Finset.disjoint_left.mp h₁.1 hp' hn
    · have hp' := (hagree z (Finset.mem_union_right _ hn)
        (Finset.mem_union_left _ hp)).mpr hp
      exact Finset.disjoint_left.mp h₀.1 hp' hn
    · exact Finset.disjoint_left.mp h₁.1 hp hn
  have hnegative : ∀ z ∈ N₀ ∪ N₁, z ∉ I.forcedSet (P₀ ∪ P₁) := by
    intro z hzN hzF
    have hzshape : z.length ≤ (k : Ordinal.{u}) ∨ z.length = Ordinal.omega0 := by
      rcases Finset.mem_union.mp hzN with hz | hz
      · exact hshape h₀ z (Finset.mem_union_right _ hz)
      · exact hshape h₁ z (Finset.mem_union_right _ hz)
    rw [hforced] at hzF
    have hzP : z ∈ P₀ ∪ P₁ := by
      rcases hzF with hzF | hzF
      · exact Finset.mem_union_left _ (hshort h₀ hc₀ z hzF hzshape)
      · exact Finset.mem_union_right _ (hshort h₁ hc₁ z hzF hzshape)
    exact Finset.disjoint_left.mp hdis hzP hzN
  have hbranch {P N Q R : Finset I.Node}
      (hp : I.IsPrepared P N k) (hq : I.IsPrepared Q R k)
      (hcp : I.signedCell P N ≠ ⊥) (hcq : I.signedCell Q R ≠ ⊥)
      (ha : ∀ z, z ∈ I.cellSupport P N → z ∈ I.cellSupport Q R →
        (z ∈ P ↔ z ∈ Q))
      (η : I.Node) (hη : η ∈ P) (hηbranch : η.length = Ordinal.omega0) (i : ℕ) :
      η.restrict i 1 ∉ I.forcedSet (P ∪ Q) ∨
        η.restrict i 2 ∉ I.forcedSet (P ∪ Q) := by
    have hηS : η ∈ I.cellSupport P N := Finset.mem_union_left _ hη
    have hηdata := I.branch_restriction_data η hηbranch
    by_contra hbad
    push Not at hbad
    by_cases hi : i < k
    · have htransfer (m : Fin 3) (hm : η.restrict i m ∈ I.forcedSet (P ∪ Q)) :
          η.restrict i m ∈ I.forcedSet P := by
        rw [hforced] at hm
        rcases hm with hm | hm
        · exact hm
        · have hmQ := hshort hq hcq _ hm (Or.inl (by
            rw [hηdata.1 i m]
            exact_mod_cast (show i + 1 ≤ k by omega)))
          have hmP := (ha _ (hp.2.2.2.2 η hηS hηbranch i hi m)
            (Finset.mem_union_left _ hmQ)).mpr hmQ
          exact Or.inl hmP
      rcases ((I.cell_nonzero_iff P N hp.1).mp hcp).2 η hη hηbranch i with h | h
      · exact h (htransfer 1 hbad.1)
      · exact h (htransfer 2 hbad.2)
    · have hik : k ≤ i := Nat.le_of_not_gt hi
      have hlong (m : Fin 3) : (η.restrict i m).length > (k : Ordinal.{u}) := by
        rw [hηdata.1 i m]
        exact_mod_cast (show k < i + 1 by omega)
      have hsupply (m : Fin 3) (hm : η.restrict i m ∈ I.forcedSet (P ∪ Q)) :
          ∃ ζ ∈ P ∪ Q, ζ.length = Ordinal.omega0 ∧
            η.restrict i m = ζ.restrict i 0 ∧ η.rawPrefix k = ζ.rawPrefix k := by
        rcases hm with hm | ⟨ζ, hζ, hζbranch, j, heq⟩
        · have hsh : (η.restrict i m).length ≤ (k : Ordinal.{u}) ∨
              (η.restrict i m).length = Ordinal.omega0 := by
            rcases Finset.mem_union.mp hm with hm | hm
            · exact hshape hp _ (Finset.mem_union_left _ hm)
            · exact hshape hq _ (Finset.mem_union_left _ hm)
          rcases hsh with hsh | hsh
          · exact (not_le_of_gt (hlong m) hsh).elim
          · exact (ne_of_lt (Ordinal.natCast_lt_omega0 (i + 1))
              ((hηdata.1 i m).symm.trans hsh)).elim
        · obtain ⟨hij, hprefix⟩ := hηdata.2.2 ζ hζbranch i j m 0 heq
          subst j
          exact ⟨ζ, hζ, hζbranch, heq, hprefix k hik⟩
      have hother (m : Fin 3) (hm : m ≠ 0)
          (ζ : I.Node) (hζ : ζ ∈ P ∪ Q) (hζbranch : ζ.length = Ordinal.omega0)
          (heq : η.restrict i m = ζ.restrict i 0)
          (hprefix : η.rawPrefix k = ζ.rawPrefix k) : ζ ∈ Q := by
        rcases Finset.mem_union.mp hζ with hζ | hζ
        · have heqnode : η = ζ := by
            by_contra hne
            exact hp.2.2.2.1 η hηS hηbranch ζ
              (Finset.mem_union_left _ hζ) hζbranch hne hprefix
          subst ζ
          exact (hηdata.2.1 i m 0 hm heq).elim
        · exact hζ
      obtain ⟨ζ₁, hζ₁, hζ₁branch, heq₁, hprefix₁⟩ := hsupply 1 hbad.1
      obtain ⟨ζ₂, hζ₂, hζ₂branch, heq₂, hprefix₂⟩ := hsupply 2 hbad.2
      have hζ₁Q := hother 1 (by decide) ζ₁ hζ₁ hζ₁branch heq₁ hprefix₁
      have hζ₂Q := hother 2 (by decide) ζ₂ hζ₂ hζ₂branch heq₂ hprefix₂
      have hζeq : ζ₁ = ζ₂ := by
        by_contra hne
        exact hq.2.2.2.1 ζ₁ (Finset.mem_union_left _ hζ₁Q) hζ₁branch
          ζ₂ (Finset.mem_union_left _ hζ₂Q) hζ₂branch hne
          (hprefix₁.symm.trans hprefix₂)
      subst ζ₂
      exact hηdata.2.1 i 1 2 (by decide) (heq₁.trans heq₂.symm)
  have hpositive : ∀ η ∈ P₀ ∪ P₁, η.length = Ordinal.omega0 → ∀ i : ℕ,
      η.restrict i 1 ∉ I.forcedSet (P₀ ∪ P₁) ∨
        η.restrict i 2 ∉ I.forcedSet (P₀ ∪ P₁) := by
    intro η hη hηbranch i
    rcases Finset.mem_union.mp hη with hη | hη
    · exact hbranch h₀ h₁ hc₀ hc₁ hagree η hη hηbranch i
    · have h := hbranch h₁ h₀ hc₁ hc₀
        (fun z hz₁ hz₀ ↦ (hagree z hz₀ hz₁).symm) η hη hηbranch i
      simpa only [Finset.union_comm] using h
  have hcell := (I.cell_nonzero_iff (P₀ ∪ P₁) (N₀ ∪ N₁) hdis).mpr
    ⟨hnegative, hpositive⟩
  simpa only [Tree.signedCell, Finset.inf_union, inf_assoc, inf_left_comm,
    inf_comm] using hcell

end Paper
