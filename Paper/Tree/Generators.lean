import Paper.Tree.BranchRestrictions
import Paper.Tree.CellTest

/-!
# Nonzero and distinct tree-algebra generators

Source: `literature/nonfree_tree_algebra_lecture.pdf`, Corollary 3.17,
Section 3.5, page 17.

The theorem records that the distinguished generator attached to every node of a
tree algebra is nonzero and that the assignment of generators to nodes is
injective.
-/

namespace Paper

universe u

/-- Every tree-algebra generator is nonzero, and distinct nodes have distinct generators.

Source: Corollary 3.17 in Section 3.5 of
`literature/nonfree_tree_algebra_lecture.pdf`, page 17.

Proof: use the satisfying-assignment realization of `BA(I)` from Definition 3.10
together with the signed-cell criterion of Lemma 3.14. For a node `v`, take the
positive set `{v}` and the empty negative set. Its forced set contains `v` and,
when `v` is a branch, only the zeroth restrictions of `v`. At each branch level
the first and second restrictions are distinct from that zeroth restriction, and
restrictions at different levels have different finite lengths, so neither of
the two nonzero restrictions belongs to the forced set. The cell test therefore
gives `generator v ≠ ⊥`.

For distinct nodes `v` and `w`, choose the finite one as `v` when one exists;
then its forced set is just `{v}`, so `w` is outside it. If both are branches,
every forced element other than `v` is a finite zeroth restriction of `v`, and
the other branch `w` is outside the forced set. The same cell test applied to
positive set `{v}` and negative set `{w}` gives
`generator v ⊓ (generator w)ᶜ ≠ ⊥`. Equality of the two generators would make
this meet zero, so the generators are distinct. The argument includes the root,
trees with no branches, and the trivial-looking one-node tree; no nonemptiness
or branching hypothesis is added.
-/
theorem Tree.generator_nonzero_and_injective {L : Set (Ordinal.{u})} (I : Tree L) :
    (∀ v : I.Node, I.generator v ≠ ⊥) ∧ Function.Injective I.generator := by
  classical
  have forced (v z : I.Node) :
      z ∈ I.forcedSet {v} ↔
        z = v ∨ v.length = Ordinal.omega0 ∧ ∃ i : ℕ, z = v.restrict i 0 := by
    simp [Tree.forcedSet]
  have allowed (v : I.Node) :
      ∀ η ∈ ({v} : Finset I.Node), η.length = Ordinal.omega0 → ∀ i : ℕ,
        η.restrict i 1 ∉ I.forcedSet {v} ∨ η.restrict i 2 ∉ I.forcedSet {v} := by
    intro η hη hbranch i
    obtain rfl := Finset.mem_singleton.mp hη
    obtain ⟨hfinite, hinj⟩ := I.branch_restriction_properties η hbranch
    apply Or.inl
    intro h
    rcases (forced η _).mp h with heq | ⟨_, j, heq⟩
    · have hlt := hfinite i 1
      rw [heq, hbranch] at hlt
      exact (lt_irrefl _) hlt
    · have hpair : (i, (1 : Fin 3)) = (j, (0 : Fin 3)) := hinj heq
      exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.snd hpair)
  constructor
  · intro v
    simpa [Tree.signedCell] using
      (I.cell_nonzero_iff {v} ∅ (by simp)).mpr ⟨by simp, allowed v⟩
  · have separate (v w : I.Node) (hne : v ≠ w)
        (hbranch : v.length = Ordinal.omega0 → w.length = Ordinal.omega0) :
        I.generator v ≠ I.generator w := by
      have outside : w ∉ I.forcedSet {v} := by
        intro h
        rcases (forced v w).mp h with heq | ⟨hv, j, heq⟩
        · exact hne heq.symm
        · have hlt := (I.branch_restriction_properties v hv).1 j 0
          rw [← heq, hbranch hv] at hlt
          exact (lt_irrefl _) hlt
      have hcell := (I.cell_nonzero_iff {v} {w} (by simpa using hne)).mpr
        ⟨by simpa using outside, allowed v⟩
      intro heq
      exact hcell (by simp [Tree.signedCell, heq])
    intro v w heq
    by_contra hne
    by_cases hv : v.length = Ordinal.omega0
    · exact separate w v (Ne.symm hne) (fun _ ↦ hv) heq.symm
    · exact separate v w hne (fun h ↦ (hv h).elim) heq

end Paper
