import Mathlib.Data.Fintype.Sum
import Paper.BooleanAlgebra.CoproductMeetZero
import Paper.BooleanAlgebra.FiniteCoverZero
import Paper.BooleanAlgebra.FiniteMeetCongruence
import Paper.BooleanAlgebra.FiniteMeetFilter
import Paper.BooleanAlgebra.InsertionCoordinates
import Paper.BooleanAlgebra.InsertionRectangle
import Paper.BooleanAlgebra.PresentationIntervalZero
import Paper.BooleanAlgebra.PresentationMeetRestriction
import Paper.BooleanAlgebra.TermHomCompatibility

/-!
# The zero test at one insertion

Source: Lemma 7.13, §7.4, p. 51 of
`literature/nonfree_tree_algebra_lecture.pdf`.

The inserted algebra is a countable coproduct of copies of one Boolean algebra.
Old inputs and new inputs have separate finite sets of slots. A new slot records
its piece label, its copy label, and its value in that copy. Repeated labels and
repeated values are allowed. All signs are tested, with inputs from other pieces
replaced by the false bit on the piece currently under consideration.
-/

universe u

namespace Paper

/-- Lemma 7.13: the zero test at one positive insertion.

Source: `literature/nonfree_tree_algebra_lecture.pdf`, §7.4, Lemma 7.13, p. 51.

`copies` is `G = *_{m < ω} E^(m)`. The old inputs `z` belong to the old dense
algebra. The new input at slot `j` is the old image of `p.pieces (label j)` met
with the inserted image of the copy element `x j`. The off-piece test takes
complements in `C`. In a copy entry, complements and the finite meet are taken
in `E`, before applying the copy inclusion.

The sign list `τ` includes all new slots. The bits at other labels are ignored
by replacing them with `false`, so this is exactly the paper's sign list on the
remaining new inputs, with harmless repetitions of the same test. The set of
copies in the existential quantifier contains exactly those with an input on
the selected piece. Empty old lists give the old entry `p.pieces n`; empty copy
meets give the unit of `E`; and an empty new list leaves just the off-piece test.

Proof: Put `v = sup_{n ∈ L} a_n`. The old elements `¬v` and the pieces `a_n`
for `n ∈ L` are a disjoint partition of one, by the pairwise disjointness of
the chosen family. The old map preserves this finite partition. A term is zero
exactly when all its restrictions to these intervals are zero. Meeting with an
interval unit preserves the Boolean operations with their relative meanings.
On `¬v`, every new input is zero, so the restriction is the old image of
`T(z,0) ∧ ¬v`. The old map reflects zero: in the positive branch this follows
from the injectivity of the old-factor inclusion and the completion embedding,
together with the complementary first coordinate of the product construction.

On `a_n`, inputs on other pieces are zero, while an input on this piece is
`a_n ∧ x_j`. Its complement relative to the piece is `a_n ∧ ¬x_j`, since
`a_n ≤ u`, the unit of the inserted factor. Apply the finite signed-cell zero
criterion `presentationTerm_zero_iff_cells` to the remaining slots in the
relative interval. The selected truth assignments are exactly those in the
statement. Group the old signed inputs into
`a_n ∧ inf_i z_i^(σ_i)` and group the new signed inputs by their copy labels.
This gives a rectangle in `(C ↾ u) * G`, and then a rectangle in the countable
coproduct defining `G`. The rectangle test (Lemma 2.17), first for the two
factors and then for the used copies, says that it is zero exactly when its old
entry or one of its copy entries is zero. Its factors are nontrivial: `u > 0`
gives nontriviality of `C ↾ u`, and the insertion data and the hypothesis on
`E` give the other factors. The completion embedding preserves and reflects
zero. Consequently each selected cell vanishes exactly under the displayed
disjunction. The cell zero criterion and the finite partition give both
directions of the asserted equivalence. No independence of inputs within a
copy is assumed; repeated occurrences are met inside that copy before using
the rectangle test.
-/
theorem insertion_zero_iff {C E : Type u} [CompleteBooleanAlgebra C]
    [BooleanAlgebra E] [Nontrivial E]
    (copies : BooleanCoproductData.{0, u, u} (fun _ : ℕ ↦ E))
    (p : BooleanInsertionParameters C copies.Carrier) (hupos : ⊥ < p.element)
    {r s : ℕ} (t : BooleanTerm (Fin r ⊕ Fin s))
    (z : Fin r → p.oldDense) (label : Fin s → p.labels)
    (copy : Fin s → ℕ) (x : Fin s → E) :
    let I := booleanInsertion p
    let L : Finset p.labels := Finset.univ.image label
    let v : C := L.sup p.pieces
    t.eval (Sum.elim (fun i ↦ I.old (z i : C))
      (fun j ↦ I.old (p.pieces (label j)) ⊓ I.inserted (copies.inclusion (copy j) (x j)))) =
        (⊥ : I.Carrier) ↔
      (t.eval (Sum.elim (fun i ↦ (z i : C)) (fun _ ↦ (⊥ : C))) ⊓ vᶜ = ⊥) ∧
      (∀ n ∈ L, ∀ (σ : Fin r → Bool) (τ : Fin s → Bool),
        t.eval (Sum.elim σ (fun j ↦ if label j = n then τ j else false)) = true →
        (p.pieces n ⊓ Finset.univ.inf
          (fun i ↦ if σ i then (z i : C) else (z i : C)ᶜ) = ⊥) ∨
        ∃ m ∈ (Finset.univ.filter (fun j ↦ label j = n)).image copy,
          (Finset.univ.filter (fun j ↦ label j = n ∧ copy j = m)).inf
            (fun j ↦ if τ j then x j else (x j)ᶜ) = ⊥) := by
  classical
  let : Nontrivial copies.Carrier := p.nontrivial
  dsimp only
  unfold booleanInsertion
  rw [dite_eq_right (ne_of_gt hupos)]
  let old := positiveInsertionOldHom C copies.Carrier p.element
  let ins := positiveInsertionInserted C copies.Carrier p.element
  let bP : Fin r ⊕ Fin s → positiveInsertionCarrier C copies.Carrier p.element :=
    Sum.elim (fun i ↦ old (z i : C))
      (fun j ↦ old (p.pieces (label j)) ⊓ ins (copies.inclusion (copy j) (x j)))
  let bC : Fin r ⊕ Fin s → C :=
    Sum.elim (fun i ↦ (z i : C)) (fun _ ↦ ⊥)
  let L : Finset p.labels := Finset.univ.image label
  let v : C := L.sup p.pieces
  change t.eval bP = (⊥ : positiveInsertionCarrier C copies.Carrier p.element) ↔
    (t.eval bC ⊓ vᶜ = ⊥) ∧
      (∀ n ∈ L, ∀ (σ : Fin r → Bool) (τ : Fin s → Bool),
        t.eval (Sum.elim σ (fun j ↦ if label j = n then τ j else false)) = true →
        (p.pieces n ⊓ Finset.univ.inf
          (fun i ↦ if σ i then (z i : C) else (z i : C)ᶜ) = ⊥) ∨
        ∃ m ∈ (Finset.univ.filter (fun j ↦ label j = n)).image copy,
          (Finset.univ.filter (fun j ↦ label j = n ∧ copy j = m)).inf
            (fun j ↦ if τ j then x j else (x j)ᶜ) = ⊥)
  have hpart := hom_zero_iff_finite_cover old L p.pieces
  change t.eval bP = ⊥ ↔ _
  rw [hpart (t.eval bP)]
  have hcoord := positiveInsertion_coordinates (C := C) (G := copies.Carrier)
    p.element hupos
  dsimp at hcoord
  have holdinj : Function.Injective old := hcoord.1.1
  obtain ⟨jG, _, hjG⟩ := hcoord.2.2.2.2.2
  change ∀ g, (jG g).val = ins g at hjG
  have hins_inf (g h : copies.Carrier) : ins (g ⊓ h) = ins g ⊓ ins h := by
    rw [← hjG (g ⊓ h), map_inf]
    change (jG g).val ⊓ (jG h).val = _
    rw [hjG, hjG]
  have hins_top : ins ⊤ = old p.element := by
    rw [← hjG ⊤, map_top]
    rfl
  have hins_compl (g : copies.Carrier) : ins gᶜ = old p.element ⊓ (ins g)ᶜ := by
    rw [← hjG gᶜ, map_compl']
    change old p.element ⊓ (jG g).valᶜ = _
    rw [hjG]
  have hpv (j : Fin s) : p.pieces (label j) ≤ v := by
    exact Finset.le_sup (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hdisj (j : Fin s) : p.pieces (label j) ⊓ vᶜ = (⊥ : C) := by
    apply le_bot_iff.mp
    calc
      p.pieces (label j) ⊓ vᶜ ≤ v ⊓ vᶜ := inf_le_inf_right _ (hpv j)
      _ = ⊥ := inf_compl_self v
  have hold_zero (a : C) :
      old a = (⊥ : positiveInsertionCarrier C copies.Carrier p.element) ↔ a = ⊥ := by
    constructor
    · intro h
      apply holdinj
      exact h.trans (map_bot old).symm
    · intro h
      rw [h, map_bot]
  have hoff_eval :
      t.eval bP ⊓ old (vᶜ) = old (t.eval bC ⊓ vᶜ) := by
    have hm := BooleanTerm.eval_inf_restrict t bP (old (vᶜ))
    have hassign :
        (fun q ↦ bP q ⊓ old (vᶜ)) = fun q ↦ old (bC q ⊓ vᶜ) := by
      funext q
      cases q with
      | inl i =>
          dsimp [bP, bC]
          rw [← map_inf]
      | inr j =>
          change (old (p.pieces (label j)) ⊓ ins (copies.inclusion (copy j) (x j))) ⊓
            old (vᶜ) = old (⊥ ⊓ vᶜ)
          calc
            _ = (old (p.pieces (label j)) ⊓ old (vᶜ)) ⊓
                ins (copies.inclusion (copy j) (x j)) := by ac_rfl
            _ = _ := by rw [← map_inf, hdisj j, map_bot]; simp
    rw [hassign] at hm
    calc
      t.eval bP ⊓ old (vᶜ) =
          t.eval (fun q ↦ old (bC q ⊓ vᶜ)) ⊓ old (vᶜ) := hm
      _ = old (t.eval (fun q ↦ bC q ⊓ vᶜ)) ⊓ old (vᶜ) := by
        rw [← BooleanTerm.eval_hom old (fun q ↦ bC q ⊓ vᶜ) t]
      _ = old (t.eval (fun q ↦ bC q ⊓ vᶜ) ⊓ vᶜ) := by rw [map_inf]
      _ = old (t.eval bC ⊓ vᶜ) := by
        congr 1
        exact (BooleanTerm.eval_inf_restrict t bC (vᶜ)).symm

  have hoff_zero : t.eval bP ⊓ old (vᶜ) = ⊥ ↔ t.eval bC ⊓ vᶜ = ⊥ := by
    rw [hoff_eval, hold_zero]
  have hpiece_zero (n : p.labels) :
      t.eval bP ⊓ old (p.pieces n) = ⊥ ↔
        ∀ (σ : Fin r → Bool) (τ : Fin s → Bool),
          t.eval (Sum.elim σ (fun j ↦ if label j = n then τ j else false)) = true →
            (p.pieces n ⊓ Finset.univ.inf
              (fun i ↦ if σ i then (z i : C) else (z i)ᶜ) = ⊥) ∨
            ∃ m ∈ (Finset.univ.filter (fun j ↦ label j = n)).image copy,
              (Finset.univ.filter (fun j ↦ label j = n ∧ copy j = m)).inf
                (fun j ↦ if τ j then x j else (x j)ᶜ) = ⊥ := by
    let q := old (p.pieces n)
    let F : Finset (Fin s) := Finset.univ.filter (fun j ↦ label j = n)
    have hcell_zero (σ : Fin r → Bool) (τ : Fin s → Bool) :
        q ⊓ Finset.univ.inf (fun a ↦
          if (Sum.elim σ (fun j ↦ if label j = n then τ j else false)) a
          then bP a else (bP a)ᶜ) = ⊥ ↔
          (p.pieces n ⊓ Finset.univ.inf
            (fun i ↦ if σ i then (z i : C) else (z i)ᶜ) = ⊥) ∨
          ∃ m ∈ F.image copy,
            (F.filter (fun j ↦ copy j = m)).inf
              (fun j ↦ if τ j then x j else (x j)ᶜ) = ⊥ := by
      let oldCell : C := Finset.univ.inf
        (fun i ↦ if σ i then (z i : C) else (z i)ᶜ)
      let gsign : Fin s → copies.Carrier := fun j ↦
        if τ j then copies.inclusion (copy j) (x j)
        else (copies.inclusion (copy j) (x j))ᶜ
      let gmeet : copies.Carrier := F.inf gsign
      let newSigned : Fin s → positiveInsertionCarrier C copies.Carrier p.element := fun j ↦
        if (if label j = n then τ j else false)
        then bP (.inr j) else (bP (.inr j))ᶜ
      have holdinf :
          Finset.univ.inf (fun i : Fin r ↦
            if σ i then bP (.inl i) else (bP (.inl i))ᶜ) = old oldCell := by
        change _ = old (Finset.univ.inf (fun i : Fin r ↦
          if σ i then (z i : C) else (z i : C)ᶜ))
        rw [map_finset_inf]
        apply Finset.inf_congr rfl
        intro i hi
        by_cases hiσ : σ i = true
        · simp [hiσ, bP]
        · have hiσ' : σ i = false := Bool.eq_false_of_not_eq_true hiσ
          simp [hiσ', bP, map_compl']
      have hqu : q ≤ old p.element := by
        change old (p.pieces n) ≤ old p.element
        exact OrderHomClass.mono old (p.pieces_le n)
      have hqins_compl (g : copies.Carrier) : q ⊓ (ins g)ᶜ = q ⊓ ins gᶜ := by
        rw [hins_compl, ← inf_assoc, inf_eq_left.mpr hqu]
      have houtside (j : Fin s) (hj : label j ≠ n) : q ⊓ bP (.inr j) = ⊥ := by
        dsimp [q, bP]
        have hd : p.pieces n ⊓ p.pieces (label j) = (⊥ : C) :=
          disjoint_iff.mp (p.pieces_disjoint (by intro h; exact hj h.symm))
        rw [← inf_assoc, ← map_inf, hd, map_bot]
        simp
      have hqnew : q ⊓ Finset.univ.inf newSigned = q ⊓ F.inf newSigned := by
        apply inf_finset_inf_filter
        intro j hj hjn
        have hz := houtside j hjn
        have hc : q ≤ (bP (.inr j))ᶜ :=
          le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hz)
        simpa [newSigned, hjn] using hc
      have hqsign (j : Fin s) (hj : j ∈ F) :
          q ⊓ newSigned j = q ⊓ ins (gsign j) := by
        have hjn := (Finset.mem_filter.mp hj).2
        dsimp only [newSigned, gsign]
        simp only [hjn, ↓reduceIte]
        rw [show bP (.inr j) = q ⊓ ins (copies.inclusion (copy j) (x j)) by
          simp [bP, q, hjn]]
        cases ht : τ j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [compl_inf, inf_sup_left]
          simpa using hqins_compl (copies.inclusion (copy j) (x j))
        · simp
      have hqnewsign : q ⊓ F.inf newSigned = q ⊓ F.inf (fun j ↦ ins (gsign j)) :=
        inf_finset_inf_congr q F _ _ hqsign
      have hqinsinf : ∀ A : Finset (Fin s),
          q ⊓ A.inf (fun j ↦ ins (gsign j)) = q ⊓ ins (A.inf gsign) := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp [hins_top, inf_eq_left.mpr hqu]
        | @insert j A hj ih =>
            simp only [Finset.inf_insert]
            rw [hins_inf]
            calc
              q ⊓ (ins (gsign j) ⊓ A.inf (fun j ↦ ins (gsign j))) =
                  (q ⊓ ins (gsign j)) ⊓ (q ⊓ A.inf (fun j ↦ ins (gsign j))) := by
                    simp [inf_assoc, inf_left_comm]
              _ = (q ⊓ ins (gsign j)) ⊓ (q ⊓ ins (A.inf gsign)) := by rw [ih]
              _ = _ := by simp [inf_assoc, inf_left_comm]
      have hcell :
          q ⊓ Finset.univ.inf (fun a ↦
            if (Sum.elim σ (fun j ↦ if label j = n then τ j else false)) a
            then bP a else (bP a)ᶜ) =
              old (p.pieces n ⊓ oldCell) ⊓ ins gmeet := by
        rw [← Finset.univ_disjSum_univ, Finset.inf_disjSum]
        change q ⊓ ((Finset.univ.inf (fun i : Fin r ↦
          if σ i then bP (.inl i) else (bP (.inl i))ᶜ)) ⊓
          Finset.univ.inf newSigned) = _
        rw [holdinf]
        calc
          q ⊓ (old oldCell ⊓ Finset.univ.inf newSigned) =
              (q ⊓ old oldCell) ⊓ (q ⊓ Finset.univ.inf newSigned) := by
                simp [inf_assoc, inf_left_comm]
          _ = (q ⊓ old oldCell) ⊓ (q ⊓ ins gmeet) := by
            rw [hqnew, hqnewsign, hqinsinf]
          _ = (q ⊓ old oldCell) ⊓ ins gmeet := by
            simp [inf_assoc, inf_left_comm]
          _ = _ := by rw [show q ⊓ old oldCell = old (p.pieces n ⊓ oldCell) from
            (map_inf old (p.pieces n) oldCell).symm]
      have hgmeet : gmeet = F.inf (fun j ↦ copies.inclusion (copy j)
          (if τ j then x j else (x j)ᶜ)) := by
        apply Finset.inf_congr rfl
        intro j hj
        cases ht : τ j <;> simp [gsign, ht, map_compl']
      rw [hcell, positiveInsertion_rectangle_zero_iff p.element hupos _
        (inf_le_left.trans (p.pieces_le n)),
        hgmeet, coproduct_finset_inf_zero_iff]
    constructor
    · intro hzero σ τ hσ
      simpa [F, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using
        (hcell_zero σ τ).mp ((presentationTerm_inf_zero_iff_cells q t bP).mp hzero
          (Sum.elim σ (fun j ↦ if label j = n then τ j else false)) hσ)
    · intro hright
      apply (presentationTerm_inf_zero_iff_cells q t bP).mpr
      intro ε hε
      by_cases hout : ∃ j : Fin s, label j ≠ n ∧ ε (.inr j) = true
      · obtain ⟨j, hjn, hjtrue⟩ := hout
        have hpdisj : p.pieces n ⊓ p.pieces (label j) = (⊥ : C) := by
          exact disjoint_iff.mp (p.pieces_disjoint (by
            intro h
            exact hjn h.symm))
        have hzj : q ⊓ bP (.inr j) = (⊥ : positiveInsertionCarrier C copies.Carrier p.element) := by
          dsimp [q, bP]
          rw [← inf_assoc, ← map_inf, hpdisj, map_bot]
          simp
        apply bot_unique
        have hle := Finset.inf_le (s := (Finset.univ : Finset (Fin r ⊕ Fin s)))
          (f := fun a ↦ if ε a then bP a else (bP a)ᶜ) (Finset.mem_univ (.inr j))
        have hle' : Finset.univ.inf (fun a ↦ if ε a then bP a else (bP a)ᶜ) ≤ bP (.inr j) := by
          simpa [hjtrue] using hle
        calc
          q ⊓ Finset.univ.inf (fun a ↦ if ε a then bP a else (bP a)ᶜ) ≤
              q ⊓ bP (.inr j) := inf_le_inf_left _ hle'
          _ = ⊥ := hzj
      · let σ : Fin r → Bool := fun i ↦ ε (.inl i)
        let τ : Fin s → Bool := fun j ↦ ε (.inr j)
        have heps :
            Sum.elim σ (fun j ↦ if label j = n then τ j else false) = ε := by
          funext a
          cases a with
          | inl i => rfl
          | inr j =>
              by_cases hj : label j = n
              · simp [σ, τ, hj]
              · have hf : ε (.inr j) ≠ true := by
                  intro h
                  exact hout ⟨j, hj, h⟩
                simp [σ, τ, hj, hf]
        have hσ : t.eval (Sum.elim σ (fun j ↦ if label j = n then τ j else false)) = true := by
          rw [heps]
          exact hε
        have hh := (hcell_zero σ τ).mpr (by
          simpa [F, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using hright σ τ hσ)
        rw [heps] at hh
        exact hh

  constructor
  · rintro ⟨hoff, hpieces⟩
    refine ⟨?_, ?_⟩
    · have h := hoff_zero.mp hoff
      simpa [L, v] using h
    · intro n hn σ τ hσ
      exact (hpiece_zero n).mp (hpieces n hn) σ τ hσ
  · rintro ⟨hoff, hpieces⟩
    refine ⟨?_, ?_⟩
    · apply hoff_zero.mpr
      simpa [L, v] using hoff
    · intro n hn
      exact (hpiece_zero n).mpr (hpieces n hn)


end Paper
