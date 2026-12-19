import Paper.Tree.TypeNamePullback
import Paper.Tree.RealizeSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Types over a parameter set from singleton and parameter-free types

Source: the atomic-test argument in Lemma 4.15, pp. 30–31, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u v

/-- The parameter-free tuple type and its singleton types over a fixed parameter set
jointly determine the tuple type over that set. Source: Lemma 4.15, pp. 30–31.

Proof: an atom uses at most two starting names. When both are tuple names, relabel them
into the parameter-free tuple type. A mixed atom uses only one tuple position, so relabel
that position into its singleton type over the parameter set. When both names are
parameters, their interpretations are fixed. Empty supports agree directly, and a
one-name support is a repeated pair. Realization depends only on the free-name support;
Boolean induction then transfers every QF formula. Empty index and parameter types, root
terms, and repeated tuple values require no additional assumptions. -/
theorem qftpOver_of_singletons
    {L : Set (Ordinal.{u})} {I : Paper.Tree L} {ι : Type v}
    (P : Set I.Node) (a a' : ι → I.Node)
    (hbase : qftp a = qftp a')
    (hsingle : ∀ i : ι,
      qftpOver (fun _ : Unit ↦ a i) P = qftpOver (fun _ : Unit ↦ a' i) P) :
    qftpOver a P = qftpOver a' P := by
  classical
  let A : ι ⊕ P → I.Node := Sum.elim a Subtype.val
  let A' : ι ⊕ P → I.Node := Sum.elim a' Subtype.val
  have base_transfer (φ : Tree.QFFormula ι P) (i0 : ι)
      (hsp : ∀ z, z ∈ φ.val.freeNameSupport → ∃ i : ι, z = Sum.inl i) :
      φ.val.Realize A ↔ φ.val.Realize A' := by
    let g : (ι ⊕ P) → (ι ⊕ Empty) := Sum.elim Sum.inl (fun _ ↦ Sum.inl i0)
    let ψ : Tree.QFFormula ι Empty :=
      ⟨φ.val.relabel g, φ.property.relabel (Sum.inl ∘ g)⟩
    have hh : ψ ∈ qftp a ↔ ψ ∈ qftp a' := by rw [hbase]
    change (φ.val.relabel g).Realize (Sum.elim a (fun e ↦ e.elim)) ↔
      (φ.val.relabel g).Realize (Sum.elim a' (fun e ↦ e.elim)) at hh
    rw [FirstOrder.Language.Formula.realize_relabel,
      FirstOrder.Language.Formula.realize_relabel] at hh
    have hl : φ.val.Realize A ↔ φ.val.Realize (Sum.elim a (fun e ↦ e.elim) ∘ g) :=
      φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default (by
        intro z hz
        rcases hsp z hz with ⟨i, rfl⟩
        rfl)
    have hr : φ.val.Realize A' ↔ φ.val.Realize (Sum.elim a' (fun e ↦ e.elim) ∘ g) :=
      φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default (by
        intro z hz
        rcases hsp z hz with ⟨i, rfl⟩
        rfl)
    exact hl.trans (hh.trans hr.symm)
  have mixed_transfer (φ : Tree.QFFormula ι P) (i : ι)
      (hsp : ∀ z, z ∈ φ.val.freeNameSupport →
        z = Sum.inl i ∨ ∃ p : P, z = Sum.inr p) :
      φ.val.Realize A ↔ φ.val.Realize A' := by
    let p : P → I.Node := Subtype.val
    let c : Unit → I.Node := fun _ ↦ a i
    let c' : Unit → I.Node := fun _ ↦ a' i
    have hc : qftpWith p c = qftpWith p c' := hsingle i
    have hc' : qftpWith p (c ∘ fun _ : ι ↦ ()) =
        qftpWith p (c' ∘ fun _ : ι ↦ ()) :=
      qftpWith_pullback_names p p c c' (fun _ : ι ↦ ()) id hc
    have hh : φ ∈ qftpWith p (c ∘ fun _ : ι ↦ ()) ↔
        φ ∈ qftpWith p (c' ∘ fun _ : ι ↦ ()) := by rw [hc']
    change φ.val.Realize (Sum.elim (c ∘ fun _ : ι ↦ ()) p) ↔
      φ.val.Realize (Sum.elim (c' ∘ fun _ : ι ↦ ()) p) at hh
    have hl : φ.val.Realize A ↔ φ.val.Realize (Sum.elim (c ∘ fun _ : ι ↦ ()) p) :=
      φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default (by
        intro z hz
        rcases hsp z hz with rfl | ⟨p', rfl⟩
        · rfl
        · rfl)
    have hr : φ.val.Realize A' ↔ φ.val.Realize (Sum.elim (c' ∘ fun _ : ι ↦ ()) p) :=
      φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default (by
        intro z hz
        rcases hsp z hz with rfl | ⟨p', rfl⟩
        · rfl
        · rfl)
    exact hl.trans (hh.trans hr.symm)
  have pair (φ : Tree.QFFormula ι P) (x y : ι ⊕ P)
      (hxy : φ.val.freeNameSupport ⊆ {x, y})
      (hφ : φ.val.IsAtomic) :
      φ.val.Realize A ↔ φ.val.Realize A' := by
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact base_transfer φ i (fun z hz ↦ by
          have hz' : z = Sum.inl i ∨ z = Sum.inl j := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxy hz
          rcases hz' with rfl | rfl
          · exact ⟨i, rfl⟩
          · exact ⟨j, rfl⟩)
      | inr p =>
        exact mixed_transfer φ i (fun z hz ↦ by
          have hz' : z = Sum.inl i ∨ z = Sum.inr p := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxy hz
          rcases hz' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨p, h⟩)
    | inr p =>
      cases y with
      | inl i =>
        exact mixed_transfer φ i (fun z hz ↦ by
          have hz' : z = Sum.inr p ∨ z = Sum.inl i := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxy hz
          rcases hz' with h | h
          · exact h.symm ▸ Or.inr ⟨p, rfl⟩
          · exact Or.inl h)
      | inr q =>
        apply φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default
        intro z hz
        have hz' : z = Sum.inr p ∨ z = Sum.inr q := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxy hz
        rcases hz' with rfl | rfl <;> rfl
  have atomic (φ : Tree.QFFormula ι P) (hφ : φ.val.IsAtomic) :
      φ.val.Realize A ↔ φ.val.Realize A' := by
    obtain ⟨r, hr, names, hnames⟩ := atomicTest_usesAtMostTwo φ hφ
    interval_cases r
    · apply φ.val.realize_iff_of_freeNameSupport_eqOn _ _ default
      intro z hz
      rw [hnames] at hz
      obtain ⟨i, hi⟩ := hz
      exact Fin.elim0 i
    · refine pair φ (names 0) (names 0) ?_ hφ
      intro z hz
      rw [hnames] at hz
      obtain ⟨i, rfl⟩ := hz
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact Set.mem_insert _ _
    · refine pair φ (names 0) (names 1) ?_ hφ
      intro z hz
      rw [hnames] at hz
      obtain ⟨i, rfl⟩ := hz
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  ext φ
  change φ.val.Realize A ↔ φ.val.Realize A'
  have aux : ∀ (ψ : Tree.language.Formula (ι ⊕ P)), ψ.IsQF →
      (ψ.Realize A ↔ ψ.Realize A') := by
    intro ψ hψ
    induction hψ with
    | falsum => rfl
    | of_isAtomic h => exact atomic ⟨_, h.isQF⟩ h
    | imp h₁ h₂ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  exact aux φ.val φ.property

end Paper.Tree
