import Paper.Tree.TypeNamePullback
import Paper.Tree.RealizeSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Joint types from comparisons with one external node

Source: the final atomic-test argument in Lemma 4.19, printed page 34 of
`literature/nonfree_tree_algebra_lecture.pdf`, using Proposition 3.7, printed page 14.
-/

namespace Paper.Tree

universe u v w

/-- Equal types of the varying tuple and of its joint tuple with each single external
entry imply equal types after adjoining the entire fixed tuple. The external index type
need not be finite. Source: the atomic-test argument in Lemma 4.19, p. 34.

Proof: every atomic formula uses at most two starting names by Proposition 3.7.
If both are external, its assignments are fixed. If both are varying, relabel it
into the varying tuple. In a mixed test relabel its one external name into the single
external slot. The respective type equalities give agreement. Empty support gives
agreement directly; one name is treated as a repeated pair. Agreement on a formula's
free-name support preserves realization. Boolean induction now gives all QF formulas.
No injectivity, nonemptiness, or finiteness of either tuple is needed. -/
theorem qftp_sum_of_singletons
    {L : Set (Ordinal.{u})} {I : Paper.Tree L} {ι : Type v} {κ : Type w}
    (fixed : κ → I.Node) (a a' : ι → I.Node)
    (hbase : qftp a = qftp a')
    (hsingle : ∀ i : κ,
      qftp (Sum.elim (fun _ : Unit ↦ fixed i) a) =
        qftp (Sum.elim (fun _ : Unit ↦ fixed i) a')) :
    qftp (Sum.elim fixed a) = qftp (Sum.elim fixed a') := by
  classical
  let A := Sum.elim fixed a
  let A' := Sum.elim fixed a'
  let empty : Empty → I.Node := fun p ↦ p.elim
  have atomic (φ : QFFormula (κ ⊕ ι) Empty) (hφ : φ.val.IsAtomic) :
      φ.val.Realize (Sum.elim A empty) ↔ φ.val.Realize (Sum.elim A' empty) := by
    have transfer {τ : Type v} (c c' : τ → I.Node) (hc : qftp c = qftp c')
        (s : κ ⊕ ι → τ)
        (hA : ∀ z, Sum.inl z ∈ φ.val.freeNameSupport → A z = c (s z))
        (hA' : ∀ z, Sum.inl z ∈ φ.val.freeNameSupport → A' z = c' (s z)) :
        φ.val.Realize (Sum.elim A empty) ↔ φ.val.Realize (Sum.elim A' empty) := by
      have hc' : qftp (c ∘ s) = qftp (c' ∘ s) :=
        qftpWith_pullback_names empty empty c c' s id hc
      have hh : φ ∈ qftp (c ∘ s) ↔ φ ∈ qftp (c' ∘ s) := by rw [hc']
      have hl : φ.val.Realize (Sum.elim A empty) ↔
          φ.val.Realize (Sum.elim (c ∘ s) empty) :=
        φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default (by
          intro z hz
          cases z with
          | inl z => exact hA z hz
          | inr z => exact z.elim)
      have hr : φ.val.Realize (Sum.elim A' empty) ↔
          φ.val.Realize (Sum.elim (c' ∘ s) empty) :=
        φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default (by
          intro z hz
          cases z with
          | inl z => exact hA' z hz
          | inr z => exact z.elim)
      exact hl.trans (hh.trans hr.symm)
    have pair (x y : κ ⊕ ι)
        (hxy : φ.val.freeNameSupport ⊆ {Sum.inl x, Sum.inl y}) :
        φ.val.Realize (Sum.elim A empty) ↔ φ.val.Realize (Sum.elim A' empty) := by
      cases x with
      | inl i =>
          cases y with
          | inl j =>
              apply φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default
              intro z hz
              have hz' : z = Sum.inl (Sum.inl i) ∨ z = Sum.inl (Sum.inl j) := by
                simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxy hz
              rcases hz' with rfl | rfl <;> rfl
          | inr j =>
              apply transfer _ _ (hsingle i) (Sum.map (fun _ ↦ ()) id)
              all_goals
                intro z hz
                have hz' : z = Sum.inl i ∨ z = Sum.inr j := by
                  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
                    using hxy hz
                rcases hz' with rfl | rfl <;> rfl
      | inr i =>
          cases y with
          | inl j =>
              apply transfer _ _ (hsingle j) (Sum.map (fun _ ↦ ()) id)
              all_goals
                intro z hz
                have hz' : z = Sum.inr i ∨ z = Sum.inl j := by
                  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
                    using hxy hz
                rcases hz' with rfl | rfl <;> rfl
          | inr j =>
              apply transfer a a' hbase (Sum.elim (fun _ ↦ i) id)
              all_goals
                intro z hz
                have hz' : z = Sum.inr i ∨ z = Sum.inr j := by
                  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
                    using hxy hz
                rcases hz' with rfl | rfl <;> rfl
    let drop : (κ ⊕ ι) ⊕ Empty → κ ⊕ ι := Sum.elim id isEmptyElim
    have drop_spec (z : (κ ⊕ ι) ⊕ Empty) : Sum.inl (drop z) = z := by
      cases z with
      | inl z => rfl
      | inr z => exact z.elim
    obtain ⟨r, hr, names, hnames⟩ := atomicTest_usesAtMostTwo φ hφ
    interval_cases r
    · apply φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default
      intro z hz
      rw [hnames] at hz
      obtain ⟨i, _⟩ := hz
      exact Fin.elim0 i
    · apply pair (drop (names 0)) (drop (names 0))
      intro z hz
      rw [hnames] at hz
      obtain ⟨i, rfl⟩ := hz
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact Or.inl (drop_spec (names 0)).symm
    · apply pair (drop (names 0)) (drop (names 1))
      intro z hz
      rw [hnames] at hz
      obtain ⟨i, rfl⟩ := hz
      fin_cases i
      · exact Or.inl (drop_spec (names 0)).symm
      · exact Or.inr (drop_spec (names 1)).symm
  ext φ
  change φ.val.Realize (Sum.elim A empty) ↔ φ.val.Realize (Sum.elim A' empty)
  have aux : ∀ (ψ : language.Formula ((κ ⊕ ι) ⊕ Empty)), ψ.IsQF →
      (ψ.Realize (Sum.elim A empty) ↔ ψ.Realize (Sum.elim A' empty)) := by
    intro ψ hψ
    induction hψ with
    | falsum => rfl
    | of_isAtomic h => exact atomic ⟨_, h.isQF⟩ h
    | imp h₁ h₂ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  exact aux φ.val φ.property

end Paper.Tree
