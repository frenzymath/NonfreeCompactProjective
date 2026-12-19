import Paper.Tree.TypeNamePullback
import Paper.Tree.RealizeSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Finite control of tuples from control of single entries

Source: Lemma 4.14, pages 29–30, and Proposition 3.7, page 14, of
`literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u v

/-- A list controlling comparisons of a fixed node with each single entry also controls
comparisons with arbitrary tuples in the same set.
Source: Lemma 4.14, pages 29–30, final atomic-test argument.

Proof: pull equality of the tuple types over the list back to each singleton slot,
and also forget the parameter names to obtain equal parameter-free tuple types.
An atomic formula uses at most two names. If both are cut slots, the latter equality
applies; if both are the fixed slot, the assignments agree. In a mixed atom only one
cut slot occurs, so the singleton hypothesis applies. Relabeling and invariance under
agreement on free-name support justify these reductions. Induction on quantifier-free
formulas finishes. Empty tuples, empty lists and repeated values are all permitted. -/
theorem qftpOverList_controls_of_singletons
    {L : Set (Ordinal.{u})} {I : Paper.Tree L} {ι : Type v}
    (K : Set I.Node) (w : I.Node) (P : List K)
    (hsingle : ∀ x x' : K,
      qftpOverList (fun _ : Unit ↦ x.val) (P.map Subtype.val) =
        qftpOverList (fun _ : Unit ↦ x'.val) (P.map Subtype.val) →
      qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x.val)) =
        qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x'.val)))
    (a a' : ι → K)
    (h : qftpOverList (fun i ↦ (a i).val) (P.map Subtype.val) =
      qftpOverList (fun i ↦ (a' i).val) (P.map Subtype.val)) :
    qftp (Sum.elim (fun _ : Unit ↦ w) (fun i ↦ (a i).val)) =
      qftp (Sum.elim (fun _ : Unit ↦ w) (fun i ↦ (a' i).val)) := by
  classical
  let b : ι → I.Node := fun i ↦ (a i).val
  let b' : ι → I.Node := fun i ↦ (a' i).val
  let A := Sum.elim (fun _ : Unit ↦ w) b
  let A' := Sum.elim (fun _ : Unit ↦ w) b'
  let empty : Empty → I.Node := fun e ↦ e.elim
  have hbase : qftp b = qftp b' := by
    have he : (P.map Subtype.val).get ∘ (fun e : Empty ↦ e.elim) = empty := by
      funext e
      exact e.elim
    simpa only [he, Function.comp_id, qftp, empty] using
      qftpWith_pullback_names _ _ b b' id (fun e : Empty ↦ e.elim) h
  have single (i : ι) :
      qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : ι ↦ b i)) =
        qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : ι ↦ b' i)) := by
    have hi : qftpOverList (fun _ : Unit ↦ b i) (P.map Subtype.val) =
        qftpOverList (fun _ : Unit ↦ b' i) (P.map Subtype.val) :=
      qftpWith_pullback_names _ _ b b' (fun _ : Unit ↦ i) id h
    have hi' := qftpWith_pullback_names empty empty _ _
      (Sum.map id (fun _ : ι ↦ ())) id (hsingle (a i) (a' i) hi)
    simp only [Function.comp_id, Sum.elim_comp_map] at hi'
    convert hi' using 1 <;> rfl
  have atomic (φ : QFFormula (Unit ⊕ ι) Empty) (hφ : φ.val.IsAtomic) :
      φ.val.Realize (Sum.elim A empty) ↔ φ.val.Realize (Sum.elim A' empty) := by
    have transfer {τ : Type v} (c c' : τ → I.Node) (hc : qftp c = qftp c')
        (s : Unit ⊕ ι → τ)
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
    have pair (x y : Unit ⊕ ι)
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
              apply transfer _ _ (single j) id
              all_goals
                intro z hz
                have hz' : z = Sum.inl i ∨ z = Sum.inr j := by
                  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
                    using hxy hz
                rcases hz' with rfl | rfl <;> rfl
      | inr i =>
          cases y with
          | inl j =>
              apply transfer _ _ (single i) id
              all_goals
                intro z hz
                have hz' : z = Sum.inr i ∨ z = Sum.inl j := by
                  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
                    using hxy hz
                rcases hz' with rfl | rfl <;> rfl
          | inr j =>
              apply transfer b b' hbase (Sum.elim (fun _ ↦ i) id)
              all_goals
                intro z hz
                have hz' : z = Sum.inr i ∨ z = Sum.inr j := by
                  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
                    using hxy hz
                rcases hz' with rfl | rfl <;> rfl
    let drop : (Unit ⊕ ι) ⊕ Empty → Unit ⊕ ι := Sum.elim id isEmptyElim
    have drop_spec (z : (Unit ⊕ ι) ⊕ Empty) : Sum.inl (drop z) = z := by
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
  have aux : ∀ (ψ : language.Formula ((Unit ⊕ ι) ⊕ Empty)), ψ.IsQF →
      (ψ.Realize (Sum.elim A empty) ↔ ψ.Realize (Sum.elim A' empty)) := by
    intro ψ hψ
    induction hψ with
    | falsum => rfl
    | of_isAtomic h => exact atomic ⟨_, h.isQF⟩ h
    | imp h₁ h₂ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  exact aux φ.val φ.property

end Paper.Tree
