import Paper.Tree.MixedTestControl
import Paper.Tree.TypeTermSubstitution

/-!
# Finite control from definitions of mixed comparisons

Source: Lemma 4.14, pages 29–30, of `literature/nonfree_tree_algebra_lecture.pdf`.
-/

namespace Paper.Tree

universe u

open FirstOrder.Language FirstOrder.Language.Structure

/-- A finite list over which all normalized mixed comparisons are quantifier-free
definable controls the joint type of a fixed node and a varying singleton in a
restriction-closed set containing the root.
Source: Lemma 4.14, pages 29–30.

Proof: A term on a cut singleton and named cut parameters stays in the cut, by induction
on terms. Equal singleton types give equal types after evaluating this term, by term
substitution. Apply those equalities to the defining formulas for mixed equality and
the two orientations of each binary relation. The mixed-test transfer theorem then
gives equality of joint types. Root terms, parameter-only terms, repeated parameters,
and fixed-point restrictions are included without separate assumptions. -/
theorem qftpOverList_controls_of_mixed_definitions
    {L : Set (Ordinal.{u})} {I : Paper.Tree L} (K : Set I.Node)
    (hroot : I.root ∈ K)
    (hclosed : ∀ y ∈ K, ∀ (i : ℕ) (m : Fin 3), y.restrict i m ∈ K)
    (w : I.Node) (P : List K)
    (hdef : ∀ s : I.Node, (s = w ∨ ∃ i m, s = w.restrict i m) →
      ∃ E : QFFormula Unit (Fin (P.map Subtype.val).length),
        (∀ y : K, s = y.val ↔
          E.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
        ∀ r : RelationSymbol 2,
          ∃ F G : QFFormula Unit (Fin (P.map Subtype.val).length), ∀ y : K,
            (RelMap (L := language) r ![s, y.val] ↔
              F.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get)) ∧
            (RelMap (L := language) r ![y.val, s] ↔
              G.val.Realize (Sum.elim (fun _ : Unit ↦ y.val) (P.map Subtype.val).get))) :
    ∀ x x' : K,
      qftpOverList (fun _ : Unit ↦ x.val) (P.map Subtype.val) =
        qftpOverList (fun _ : Unit ↦ x'.val) (P.map Subtype.val) →
      qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x.val)) =
        qftp (Sum.elim (fun _ : Unit ↦ w) (fun _ : Unit ↦ x'.val)) := by
  intro x x' h
  have params_mem (p : Fin (P.map Subtype.val).length) :
      (P.map Subtype.val).get p ∈ K := by
    obtain ⟨z, _, he⟩ := List.mem_map.mp (List.get_mem (P.map Subtype.val) p)
    rw [← he]
    exact z.property
  have term_mem (z : K)
      (t : language.Term ((Unit ⊕ Fin (P.map Subtype.val).length) ⊕ Fin 0)) :
      t.realize (Sum.elim (Sum.elim (fun _ : Unit ↦ z.val)
        (P.map Subtype.val).get) default) ∈ K := by
    induction t with
    | var a =>
        rcases a with ((a | a) | a)
        · exact z.property
        · exact params_mem a
        · exact Fin.elim0 a
    | func f ts ih =>
        cases f with
        | root => exact hroot
        | restrict i m => exact hclosed _ (ih 0) i m
  apply qftpOverList_controls_of_mixed_tests w x.val x'.val (P.map Subtype.val) h
  intro s hs t
  let y := t.realize (Sum.elim (Sum.elim (fun _ : Unit ↦ x.val)
    (P.map Subtype.val).get) default)
  let y' := t.realize (Sum.elim (Sum.elim (fun _ : Unit ↦ x'.val)
    (P.map Subtype.val).get) default)
  let t₀ : language.Term (Unit ⊕ Fin (P.map Subtype.val).length) :=
    t.relabel (Sum.elim id Fin.elim0)
  have eval (z : K) :
      t₀.realize (Sum.elim (fun _ : Unit ↦ z.val) (P.map Subtype.val).get) =
        t.realize (Sum.elim (Sum.elim (fun _ : Unit ↦ z.val)
          (P.map Subtype.val).get) default) := by
    rw [Term.realize_relabel]
    congr 1
    funext a
    cases a with
    | inl a => rfl
    | inr a => exact Fin.elim0 a
  have htype : qftpOverList (fun _ : Unit ↦ y) (P.map Subtype.val) =
      qftpOverList (fun _ : Unit ↦ y') (P.map Subtype.val) := by
    have hh := qftpWith_realize_terms (P.map Subtype.val).get
      (fun _ : Unit ↦ x.val) (fun _ : Unit ↦ x'.val) (fun _ : Unit ↦ t₀) h
    simpa only [eval x, eval x', qftpOverList] using hh
  have same (φ : QFFormula Unit (Fin (P.map Subtype.val).length)) :
      φ.val.Realize (Sum.elim (fun _ : Unit ↦ y) (P.map Subtype.val).get) ↔
        φ.val.Realize (Sum.elim (fun _ : Unit ↦ y') (P.map Subtype.val).get) := by
    change φ ∈ qftpOverList (fun _ : Unit ↦ y) (P.map Subtype.val) ↔
      φ ∈ qftpOverList (fun _ : Unit ↦ y') (P.map Subtype.val)
    rw [htype]
  obtain ⟨E, hE, hR⟩ := hdef s hs
  let z : K := ⟨y, term_mem x t⟩
  let z' : K := ⟨y', term_mem x' t⟩
  refine ⟨(hE z).trans ((same E).trans (hE z').symm), ?_⟩
  intro r
  obtain ⟨F, G, hFG⟩ := hR r
  exact ⟨(hFG z).1.trans ((same F).trans (hFG z').1.symm),
    (hFG z).2.trans ((same G).trans (hFG z').2.symm)⟩

end Paper.Tree
